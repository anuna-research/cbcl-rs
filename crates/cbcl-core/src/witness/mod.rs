//! Bounded, offline evidence obligations for sealed casts and individual acts.
//! Call after authenticating the complete message. A signed wrapper alone
//! is not authentication. Missing evidence never grants admission.
use crate::{
    canonical::{canonical_encode, dialect_hash},
    dialect::Dialect,
    message::{Message, WrapperType},
    multihash,
    protocol::{CausalViolation, VerificationResult},
    role::Cast,
    sexpr::{Atom, SExpr},
    store::ContentHash,
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec,
    vec::Vec,
};
use sha2::{Digest, Sha256};

// A field can appear in many arguments of a nested expression. Bound
// scalar copies independently from the size allowed for opaque evidence.
const MAX_SCALAR_BYTES: usize = 4096;

mod eval;
mod program;
mod snapshot;
mod syntax;
use program::{bounded, list, sym, Program, Set};
pub use snapshot::{state_snapshot, StateSnapshot};

/// Truth order. With fixed inputs conjunction takes the minimum and
/// disjunction the maximum. Only Valid discharges an obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Invalid,
    Unknown,
    Valid,
}
use Verdict::*;

impl Verdict {
    pub fn check(ok: bool) -> Self {
        if ok {
            Valid
        } else {
            Invalid
        }
    }

    pub fn admission(self) -> VerificationResult {
        match self {
            Valid => VerificationResult::Valid,
            Unknown => VerificationResult::Unknown,
            Invalid => VerificationResult::Violation(CausalViolation::Witness {
                reason: "invalid witness obligation".into(),
            }),
        }
    }
}

/// Validate every supported language, including branches under `any`.
/// Languages without an installed verifier remain structurally admissible
/// and return Unknown when evaluated.
pub fn validate_with_profiles(d: &Dialect, profiles: &dyn Profiles) -> Result<(), String> {
    let program = Program::parse(d)?;
    program
        .rules
        .values()
        .try_for_each(|r| r.validate_languages(profiles, &program.sets))
}

pub(crate) fn requires_attachment(d: &Dialect, verb: &str) -> Result<bool, String> {
    Ok(Program::parse(d)?.rules.contains_key(&Some(verb)))
}

pub(crate) fn bounded_attachment(data: &SExpr) -> bool {
    bounded(core::slice::from_ref(data), 16384, 1 << 20)
}

/// Validate every branch, including unreachable alternatives, at installation.
pub fn validate(d: &Dialect) -> Result<(), String> {
    Program::parse(d).map(|_| ())
}

/// Context-free pipelines cannot authenticate a cast or check profile
/// proofs. Route applicable messages to admission, even under a permissive
/// causal policy. A pinned, unrelated dialect can still use the same agent.
pub fn requires_admission(d: &Dialect, msg: &Message) -> bool {
    if crate::threads::hidden(msg) {
        return true;
    }
    if d.witnesses.is_empty() && d.threads.is_empty() {
        return false;
    }
    let mut cursor = msg;
    loop {
        match cursor {
            Message::Wrapped {
                wrapper: WrapperType::WithRoles,
                params,
                ..
            } => {
                let pin = params
                    .get(2)
                    .and_then(|x| crate::role::parse_dialect_pin(x).ok());
                if pin.is_none() || pin == d.hash {
                    return true;
                }
                break;
            }
            Message::Wrapped { content, .. } => cursor = content,
            Message::Dialect {
                dialect_name,
                inner,
            } => {
                if *dialect_name == d.name {
                    return true;
                }
                cursor = inner;
            }
            _ => break,
        }
    }
    msg.innermost_simple()
        .and_then(Message::performative)
        .is_some_and(|p| {
            d.defines_performative(p.name())
                || d.causal_protocol
                    .as_ref()
                    .is_some_and(|proto| proto.steps.contains_key(p.name()))
        })
}

/// Require exactly one signed identity, an unambiguous scope, and the
/// correct dialect. The host remains responsible for authenticating it.
pub fn signer<'a>(d: &Dialect, mut msg: &'a Message) -> Option<&'a str> {
    if msg.wrapper_type() == Some(WrapperType::WithThreads) {
        crate::threads::parse_root(d, msg).ok()?;
        msg = crate::threads::split(msg).0;
    }
    let mut found = None;
    let mut outer = true;
    loop {
        match msg {
            Message::Wrapped {
                wrapper,
                params,
                content,
            } => {
                if *wrapper == WrapperType::WithThreads {
                    return None;
                }
                if *wrapper == WrapperType::Signed {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(sym(params.first()?).ok()?);
                } else if *wrapper == WrapperType::WithRoles && !outer {
                    return None;
                }
                msg = content;
            }
            Message::Dialect {
                dialect_name,
                inner,
            } if *dialect_name == d.name => msg = inner,
            Message::Simple { .. } => return found,
            _ => return None,
        }
        outer = false;
    }
}

fn symbol(s: &str) -> SExpr {
    SExpr::Atom(Atom::Symbol(s.into()))
}
fn string(s: &str) -> SExpr {
    SExpr::Atom(Atom::Str(s.into()))
}

/// Native CBCL content pin over canonical typed bytes.
pub fn address(value: &SExpr) -> String {
    multihash::encode(&Sha256::digest(canonical_encode(value)).into())
}

/// Append-only, content-checked dependencies for deterministic replay.
#[derive(Default)]
pub struct Evidence {
    pub(crate) sources: crate::threads::Sources,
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
                if o.get().members != snapshot.members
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

    fn resolve<'a>(&'a self, x: &'a SExpr) -> Result<&'a SExpr, Verdict> {
        match list(x).map_err(|_| Invalid)? {
            [op, data] if op.is_symbol("inline") => Ok(data),
            [op, SExpr::Atom(Atom::Str(pin))]
                if op.is_symbol("ref") && multihash::decode(pin).is_some() =>
            {
                self.objects.get(pin).ok_or(Unknown)
            }
            _ => Err(Invalid),
        }
    }
}

/// The provider checks the named profile, its signed options, bound inputs
/// and the statement. A credential presented for another subject or proposal
/// must fail. Providers must be deterministic and return Unknown for unsupported
/// profiles. No implicit time, network or registry inputs are available here.
pub trait Profiles {
    fn verify(&self, _request: &Check<'_>) -> Verdict {
        Unknown
    }

    /// Check the signed declaration block and goal before admitting any act.
    fn validate_language(
        &self,
        _language: &Language<'_>,
        _has_set: &dyn Fn(&str) -> bool,
    ) -> Result<(), String> {
        Ok(())
    }

    /// Interpret one goal under its pinned language semantics. Unsupported
    /// languages never fall back to a profile or a CBCL message handler.
    fn verify_language(&self, _request: &LanguageCheck<'_>) -> Verdict {
        Unknown
    }
}

pub struct NoProfiles;
impl Profiles for NoProfiles {}

/// Signed `lang` block paired with a single witness judgement.
#[derive(Clone, Copy)]
pub struct Language<'a> {
    pub name: &'a str,
    pub declarations: &'a [SExpr],
    pub goal: &'a SExpr,
    pub scope: Scope,
    pub threads: &'a [crate::threads::ThreadDecl],
}

/// The only dynamic inputs to a language verifier. Bindings are typed data
/// selected from the authenticated proposal. Declarations come from the dialect.
pub struct LanguageCheck<'a> {
    pub language: Language<'a>,
    pub bindings: BTreeMap<&'a str, SExpr>,
    pub statement: &'a str,
    pub subject: &'a str,
    pub threads: crate::threads::BoundThreads<'a>,
    content: &'a eval::Content<'a>,
    attachment: Option<&'a SExpr>,
    sets: &'a BTreeMap<&'a str, Set<'a>>,
    objects: &'a Evidence,
}

impl LanguageCheck<'_> {
    /// A top-level application parameter, using the same checks as named slots.
    pub fn application_field(&self, name: &str) -> Option<SExpr> {
        if self.language.scope != Scope::Act
            || name == "witness"
            || crate::state::ROUTING_KEYWORDS.contains(&name)
        {
            return None;
        }
        self.content.select(Some(name))
    }

    /// A complete literal or pinned snapshot set. A missing snapshot must
    /// never be interpreted as an empty set.
    pub fn set(
        &self,
        name: &str,
    ) -> Result<alloc::boxed::Box<dyn ExactSizeIterator<Item = &Atom> + '_>, Verdict> {
        match self.sets.get(name) {
            Some(Set::Literal(values)) => Ok(alloc::boxed::Box::new(values.iter().copied())),
            Some(Set::Snapshot(pin)) => Ok(alloc::boxed::Box::new(
                self.objects
                    .snapshots
                    .get(*pin)
                    .ok_or(Unknown)?
                    .members
                    .iter(),
            )),
            None => Err(Invalid),
        }
    }

    /// Optional subject evidence under the language's own keyword. The
    /// verifier must establish its meaning before trusting any of these bytes.
    pub fn evidence(&self) -> Result<Option<&SExpr>, Verdict> {
        self.attachment.map(|x| self.objects.resolve(x)).transpose()
    }
}

pub struct Check<'a> {
    pub profile: &'a str,
    pub options: &'a [SExpr],
    pub predicate: &'a str,
    pub parameters: &'a [SExpr],
    /// Evaluated terms in declared order. Structured inputs keep their
    /// original CBCL types. The provider must check its expected schema.
    pub arguments: &'a [SExpr],
    pub subject: &'a str,
    pub statement: &'a str,
    pub evidence: &'a SExpr,
    pub threads: crate::threads::BoundThreads<'a>,
    sets: &'a BTreeMap<&'a str, Set<'a>>,
    objects: &'a Evidence,
}

impl Check<'_> {
    /// Resolve a static or historical set declared by the pinned dialect.
    pub fn member(&self, name: &str, value: &Atom) -> Verdict {
        snapshot::member(self.sets.get(name), value, self.objects)
    }
}

// Message parameters may interleave positional arguments and keyword pairs.
// Never treat a keyword in value position as an attachment.
fn split_act(msg: &Message) -> Result<(Message, Option<&SExpr>), Verdict> {
    let simple = msg.innermost_simple().ok_or(Invalid)?;
    let Message::Simple { params, .. } = simple else {
        return Err(Invalid);
    };
    let mut clean = simple.clone();
    let Message::Simple { params: output, .. } = &mut clean else {
        unreachable!()
    };
    output.clear();
    let mut found = None;
    let mut iter = params.iter();
    while let Some(x) = iter.next() {
        if let SExpr::Atom(Atom::Keyword(k)) = x {
            let value = iter.next().ok_or(Invalid)?;
            if k == "witness" {
                if found.replace(value).is_some() {
                    return Err(Invalid);
                }
                continue;
            }
            output.push(x.clone());
            output.push(value.clone());
        } else {
            output.push(x.clone());
        }
    }
    Ok((clean, found))
}

/// Reconstruct the challenge before collecting presentations. Cast and act
/// are separate domains. Only subsequent acts bind a completed root address.
pub fn statement(
    d: &Dialect,
    msg: &Message,
    root: &ContentHash,
    scope: Scope,
) -> Result<String, Verdict> {
    let signer = signer(d, msg).ok_or(Invalid)?;
    let (simple, _) = split_act(msg)?;
    challenge(d, msg, &simple, signer, root, scope)
}

// Use the same witness-free simple message for argument selection and
// the challenge. No provider can override the source of signed values.
fn challenge(
    d: &Dialect,
    msg: &Message,
    simple: &Message,
    signer: &str,
    root: &ContentHash,
    scope: Scope,
) -> Result<String, Verdict> {
    if simple.thread().is_none() {
        return Err(Invalid);
    }
    let (nomination, bindings) = crate::threads::split(msg);
    let anchor = match nomination {
        Message::Wrapped {
            wrapper: WrapperType::WithRoles,
            params,
            ..
        } => {
            let mut anchor = vec![symbol("cast"), params.first().ok_or(Invalid)?.clone()];
            if let Some([rows]) = bindings {
                anchor.push(SExpr::List(vec![symbol("threads"), rows.clone()]));
            }
            SExpr::List(anchor)
        }
        _ if scope == Scope::Cast => return Err(Invalid),
        _ if d.roles.is_empty()
            && matches!(simple.caused_by(), Some(crate::message::CausedBy::Begin)) =>
        {
            symbol("begin")
        }
        _ => SExpr::List(vec![symbol("root"), string(&root.0)]),
    };
    Ok(address(&SExpr::List(vec![
        symbol("cbcl-witness-v1"),
        string(&dialect_hash(d)),
        symbol(match scope {
            Scope::Cast => "cast",
            Scope::Act => "act",
        }),
        symbol(signer),
        anchor,
        simple.into(),
    ])))
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Scope {
    Cast,
    Act,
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
    let local = verify_local(d, msg, cast, root, objects, profiles);
    if local == Invalid {
        return Invalid;
    }
    crate::threads::verify(local, d, cast, root, objects, profiles)
}

pub(crate) fn verify_local(
    d: &Dialect,
    msg: &Message,
    cast: &Cast,
    root: &ContentHash,
    objects: &Evidence,
    profiles: &dyn Profiles,
) -> Verdict {
    if crate::threads::hidden(msg)
        && (crate::threads::parse_root(d, msg).as_ref() != Ok(cast)
            || crate::state::wire_address(msg) != root.0)
    {
        return Invalid;
    }
    let wrapper = match crate::threads::split(msg).0 {
        Message::Wrapped {
            wrapper: WrapperType::WithRoles,
            params,
            ..
        } => Some(params),
        _ => None,
    };
    let outer = wrapper.and_then(|params| params.get(4));
    if d.witnesses.is_empty() && d.threads.is_empty() {
        return Verdict::check(outer.is_none());
    }
    let Ok(program) = Program::parse(d) else {
        return Invalid;
    };
    if program
        .rules
        .values()
        .any(|r| r.validate_languages(profiles, &program.sets).is_err())
    {
        return Invalid;
    }
    if !d.roles.is_empty() && cast.dialect_pin.as_deref() != Some(dialect_hash(d).as_str()) {
        return Invalid;
    }
    if wrapper.is_some() && crate::threads::parse_root(d, msg).as_ref() != Ok(cast) {
        return Invalid;
    }
    let Ok((simple, inner)) = split_act(msg) else {
        return Invalid;
    };
    let Some(verb) = simple.performative() else {
        return Invalid;
    };
    let Some(signer) = signer(d, msg) else {
        return Invalid;
    };
    let mut result = Valid;
    for (scope, key, attachment) in [
        (Scope::Cast, None, outer),
        (Scope::Act, Some(verb.name()), inner),
    ] {
        if scope == Scope::Cast && wrapper.is_none() {
            continue;
        }
        let Some(rule) = program.rules.get(&key) else {
            if attachment.is_some() {
                return Invalid;
            }
            continue;
        };
        let Some(data) = attachment else {
            return Invalid;
        };
        if !bounded_attachment(data) || !syntax::evidence(data) {
            return Invalid;
        }
        let Ok(challenge) = challenge(d, msg, &simple, signer, root, scope) else {
            return Invalid;
        };
        let ctx = eval::Context {
            content: eval::Content::from_simple(&simple),
            cast,
            objects,
            profiles,
            program: &program,
            signer,
            challenge: &challenge,
        };
        result = result.min(ctx.evaluate(rule, data).unwrap_or_else(|v| v));
    }
    result
}
