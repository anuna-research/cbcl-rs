//! Reference interpreter for CBCL witness policies. The core owns admission.
//! Evidence, scoped checks, cross-thread replay and coordination live here.
#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]
extern crate alloc;

use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec,
    vec::Vec,
};
pub use cbcl_core::witness::{address, signer, statement, Scope, Verdict};
use cbcl_core::{
    canonical::dialect_hash,
    dialect::Dialect,
    message::Message,
    multihash,
    role::Cast,
    sexpr::{Atom, SExpr},
    store::ContentHash,
    threads::ThreadRoot,
    witness::{self, bounded, EnvelopeError, Request, Verifier},
};
use Verdict::*;

mod admission;
pub use admission::AdmissionMonitor;
pub mod threads;
// A field can appear in many arguments of a nested expression. Bound
// scalar copies independently from the size allowed for opaque evidence.
const MAX_SCALAR_BYTES: usize = 4096;

pub mod coordination;
mod eval;
mod language;
mod program;
mod report;
pub(crate) use report::Trace;
pub use report::{Dependency, Diagnostic, Frame, Reason, VerificationReport};
mod snapshot;
mod syntax;
use language::Language;
#[cfg(feature = "wasm")]
mod runtime;
#[cfg(feature = "wasm")]
pub use cbcl_witness_wasm::LanguageModule;
/// Without an interpreter this host cannot register language modules.
#[cfg(not(feature = "wasm"))]
pub enum LanguageModule {}
pub const MAX_LANGUAGE_FUEL: i64 = 20_000_000;
/// Reserve the entire signed allowance before each request, even if its
/// evidence is missing. Neither delivery order nor local speed affects it.
pub const MAX_PASS_FUEL: u64 = 100_000_000;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Validate,
    Verify,
}
use program::{list, sym, Program, Set};
pub use snapshot::{state_snapshot, SetInput, StateSnapshot};

/// Validate every supported language, including branches under `any`.
/// Languages without an installed verifier remain structurally admissible
/// and return Unknown when evaluated.
pub fn validate_with_profiles(d: &Dialect, profiles: &dyn Profiles) -> Result<(), String> {
    let program = Program::parse(d)?;
    program
        .validate_languages(profiles, &mut Trace::default())
        .map(|_| ())
}

/// Validate every branch, including unreachable alternatives, at installation.
pub fn validate(d: &Dialect) -> Result<(), String> {
    Program::parse(d).map(|_| ())
}

fn symbol(s: &str) -> SExpr {
    SExpr::Atom(Atom::Symbol(s.into()))
}
fn string(s: &str) -> SExpr {
    SExpr::Atom(Atom::Str(s.into()))
}

/// Append-only, content-checked dependencies for deterministic replay.
#[derive(Default)]
pub struct Evidence {
    pub(crate) roots: BTreeMap<String, ThreadRoot>,
    objects: BTreeMap<String, SExpr>,
    pub(crate) snapshots: BTreeMap<String, StateSnapshot>,
}

impl Evidence {
    pub fn insert(&mut self, pin: &str, object: SExpr) -> Result<(), String> {
        if !bounded(core::slice::from_ref(&object), 16384, 1 << 20) || address(&object) != pin {
            return Err("wrong or oversized witness object".into());
        }
        self.objects.entry(pin.into()).or_insert(object);
        Ok(())
    }

    /// A byte object cannot stand in for a replayed state set.
    pub fn insert_snapshot(&mut self, pin: &str, snapshot: StateSnapshot) -> Result<(), String> {
        if pin != snapshot.pin() {
            return Err("wrong state snapshot".into());
        }
        // A monitor can add provenance to the same immutable projection.
        // A raw snapshot can never erase this proof or replace the members.
        let stored = self.snapshots.entry(pin.into());
        match stored {
            alloc::collections::btree_map::Entry::Vacant(v) => {
                v.insert(snapshot);
            }
            alloc::collections::btree_map::Entry::Occupied(mut o) => {
                if o.get().element_type != snapshot.element_type
                    || o.get().members != snapshot.members
                    || (o.get().source.is_some()
                        && snapshot.source.is_some()
                        && o.get().source != snapshot.source)
                {
                    return Err("conflicting state snapshot".into());
                }
                if o.get().source.is_none() {
                    o.get_mut().source = snapshot.source;
                }
            }
        }
        Ok(())
    }

    fn resolve<'a>(&'a self, x: &'a SExpr, trace: &mut Trace) -> Result<&'a SExpr, Verdict> {
        match list(x).map_err(|_| trace.invalid("malformed evidence object"))? {
            [op, data] if op.is_symbol("inline") => Ok(data),
            [op, SExpr::Atom(Atom::Str(pin))]
                if op.is_symbol("ref") && multihash::decode(pin).is_some() =>
            {
                self.objects
                    .get(pin)
                    .ok_or_else(|| trace.missing(|| Dependency::Evidence(pin.clone())))
            }
            _ => Err(trace.invalid("expected inline evidence or a canonical reference")),
        }
    }
}

/// Lookup only. Both predicates and theories run through the pinned,
/// metered adapter ABI. No host callback can provide a verdict.
pub trait Profiles {
    /// Trusted local registry lookup only. CBCL checks the returned module's
    /// computed digest and executes its bytecode in a fresh metered instance.
    fn language(&self, _name: &str, _semantics: &str, _phase: Phase) -> Option<&LanguageModule> {
        None
    }
}

pub struct NoProfiles;
impl Profiles for NoProfiles {}

/// A language receives only its declared inputs. CBCL resolves the whole
/// block before dispatch, keeping goal slots separate from local names.
#[cfg_attr(not(feature = "wasm"), allow(dead_code))]
struct LanguageCheck<'a> {
    /// The goal's authenticated ?slots.
    pub bindings: BTreeMap<&'a str, SExpr>,
    /// Complete typed sets under the local names declared by `from`.
    pub inputs: BTreeMap<&'a str, SetInput<'a>>,
    pub statement: &'a str,
    pub subject: &'a str,
    attachment: Option<&'a SExpr>,
    objects: &'a Evidence,
}

impl Language<'_> {
    fn execute(
        &self,
        profiles: &dyn Profiles,
        request: Option<&LanguageCheck<'_>>,
        trace: &mut Trace,
    ) -> Verdict {
        let phase = if request.is_some() {
            Phase::Verify
        } else {
            Phase::Validate
        };
        let Some(module) = profiles.language(self.name, self.semantics, phase) else {
            return trace.missing(|| Dependency::Module(self.semantics.into()));
        };
        #[cfg(feature = "wasm")]
        {
            if module.semantics() != self.semantics {
                return trace.missing(|| Dependency::Module(self.semantics.into()));
            }
            runtime::execute(module, self, request, trace)
        }
        #[cfg(not(feature = "wasm"))]
        match *module {}
    }
}

/// The reference verifier. Borrow an existing evidence store for a single
/// call or own the store for a monitor or a quorum replica.
#[derive(Default)]
pub struct Policy<P, E = Evidence> {
    pub profiles: P,
    pub evidence: E,
}

impl<P: Profiles + ?Sized> Profiles for &P {
    fn language(&self, name: &str, semantics: &str, phase: Phase) -> Option<&LanguageModule> {
        (**self).language(name, semantics, phase)
    }
}

impl<P: Profiles, E: core::borrow::Borrow<Evidence>> Verifier for Policy<P, E> {
    fn verify(&self, request: &Request<'_>) -> Verdict {
        evaluate(
            request,
            self.evidence.borrow(),
            &self.profiles,
            &mut Trace::default(),
        )
    }
}

/// Verify this authenticated message's own obligations. As with causal
/// admission, a descendant requires an already accepted root. The monitor
/// enforces this ordering and verifies the cast exactly once, at its root.
pub fn verify(
    d: &Dialect,
    msg: &Message,
    cast: &Cast,
    root: &ContentHash,
    objects: &Evidence,
    profiles: &dyn Profiles,
) -> Verdict {
    witness::verify(
        d,
        msg,
        cast,
        root,
        &Policy {
            profiles,
            evidence: objects,
        },
    )
}

/// Explain exactly the witness checks performed by [`verify`]. The caller
/// must authenticate the message and check causal admission separately.
pub fn explain(
    d: &Dialect,
    msg: &Message,
    cast: &Cast,
    root: &ContentHash,
    objects: &Evidence,
    profiles: &dyn Profiles,
) -> VerificationReport {
    let mut trace = Trace::recording();

    let verdict = match Request::prepare(d, msg, cast, root) {
        Ok(Some(request)) => evaluate(&request, objects, profiles, &mut trace),
        Ok(None) => Valid,
        Err(e) => envelope_error(e, msg, &mut trace),
    };
    trace.finish(verdict)
}

fn envelope_error(error: EnvelopeError, msg: &Message, trace: &mut Trace) -> Verdict {
    match error {
        EnvelopeError::Malformed(reason) => trace.invalid(reason),
        EnvelopeError::MissingAttachment(scope) => {
            let start = trace.mark();
            trace.note(Invalid, || Reason::MissingAttachment);
            trace.wrap(start, || match scope {
                Scope::Cast => Frame::Cast,
                Scope::Act => Frame::Act(
                    msg.innermost_simple()
                        .and_then(Message::performative)
                        .map(|p| p.name().into())
                        .unwrap_or_default(),
                ),
            });
            Invalid
        }
    }
}

fn evaluate(
    request: &Request<'_>,
    objects: &Evidence,
    profiles: &dyn Profiles,
    trace: &mut Trace,
) -> Verdict {
    let local = verify_local(request, objects, profiles, trace);
    if local == Invalid {
        return Invalid;
    }
    threads::verify(
        local,
        request.dialect,
        request.cast,
        request.root,
        objects,
        profiles,
        trace,
    )
}

fn verify_local(
    request: &Request<'_>,
    objects: &Evidence,
    profiles: &dyn Profiles,
    trace: &mut Trace,
) -> Verdict {
    let d = request.dialect;
    let Ok(program) = Program::parse(d) else {
        return trace.invalid("invalid dialect witness declaration");
    };
    // An unavailable validator cannot certify the dialect, even if the
    // goal is under an otherwise satisfied disjunction.
    let validation = program
        .validate_languages(profiles, trace)
        .unwrap_or(Invalid);
    if validation == Invalid {
        return Invalid;
    }

    let mut result = validation;
    let Some(verb) = request.simple.performative() else {
        return trace.invalid("missing performative");
    };
    for (scope, key, attachment) in [
        (Scope::Cast, None, request.cast_evidence),
        (Scope::Act, Some(verb.name()), request.act_evidence),
    ] {
        let Some(data) = attachment else {
            continue;
        };
        let start = trace.mark();
        let frame = || match key {
            Some(name) => Frame::Act(name.into()),
            None => Frame::Cast,
        };
        let Some(rule) = program.rules.get(&key) else {
            return trace.invalid("unexpected witness attachment");
        };
        if !syntax::evidence(data) {
            trace.invalid("malformed or oversized witness attachment");
            trace.wrap(start, frame);
            return Invalid;
        }
        let Ok(challenge) = request.statement(scope) else {
            trace.invalid("invalid proposal challenge");
            trace.wrap(start, frame);
            return Invalid;
        };
        let ctx = eval::Context {
            content: eval::Content::from_simple(&request.simple),
            cast: request.cast,
            objects,
            profiles,
            program: &program,
            signer: request.signer,
            challenge: &challenge,
        };
        result = result.min(ctx.evaluate(rule, data, trace).unwrap_or_else(|v| v));
        trace.wrap(start, frame);
    }
    result
}
