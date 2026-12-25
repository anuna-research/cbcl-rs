//! Protocol boundary for signed witness obligations. Policy expressions and
//! evidence are opaque here. Authenticate the entire message before dispatch.
use crate::{
    canonical::dialect_hash,
    dialect::Dialect,
    message::{Message, WrapperType},
    protocol::{CausalViolation, VerificationResult},
    role::Cast,
    sexpr::{Atom, SExpr},
    store::ContentHash,
};
use alloc::{collections::BTreeMap, string::String, vec};

/// Conjunction takes the minimum. Only Valid discharges an obligation.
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

pub fn bounded(xs: &[SExpr], mut nodes: usize, mut bytes: usize) -> bool {
    let mut stack = vec![(xs, 0)];
    while let Some((xs, depth)) = stack.pop() {
        if depth > 32 || xs.len() > nodes {
            return false;
        }
        nodes -= xs.len();
        for x in xs {
            match x {
                SExpr::List(children) => stack.push((children, depth + 1)),
                SExpr::Atom(_) => {
                    let Some(left) = bytes.checked_sub(x.byte_size()) else {
                        return false;
                    };
                    bytes = left;
                }
            }
        }
    }
    true
}

pub fn bounded_attachment(data: &SExpr) -> bool {
    bounded(core::slice::from_ref(data), 16_384, 1 << 20)
}

/// One signed verifier invocation. Only the verifier understands the body.
#[derive(Clone, Copy, Debug)]
pub struct Obligation<'a> {
    pub language: &'a str,
    pub pin: &'a str,
    pub policy: &'a [SExpr],
}

/// None denotes the sealed nomination, Some(verb) an act.
pub fn obligations(d: &Dialect) -> Result<BTreeMap<Option<&str>, Obligation<'_>>, String> {
    use crate::shape::ShapeRule;
    if !bounded(&d.witnesses, 2048, 131072) {
        return Err("resource-limit: witness declaration size".into());
    }
    if required(d)
        && d.shapes.iter().any(|shape| {
            shape.rules.iter().any(|rule| {
                matches!(rule,
                    ShapeRule::Require{ keyword, .. } | ShapeRule::Optional{ keyword, .. }
                        if keyword == crate::keyword::WITNESS)
            })
        })
    {
        return Err(":witness is reserved for evidence in a witness dialect".into());
    }

    let mut scopes = BTreeMap::new();
    for decl in &d.witnesses {
        let SExpr::List(xs) = decl else {
            return Err("expected witness declaration".into());
        };

        let [head, SExpr::Atom(Atom::Symbol(target)), SExpr::List(body)] = xs.as_slice() else {
            return Err("expected (witness target (lang name :pin digest ...))".into());
        };
        let [lang, SExpr::Atom(Atom::Symbol(language)), SExpr::Atom(Atom::Keyword(key)), SExpr::Atom(Atom::Str(pin)), policy @ ..] =
            body.as_slice()
        else {
            return Err("expected (lang name :pin digest ...)".into());
        };
        if !head.is_symbol("witness")
            || !lang.is_symbol("lang")
            || language.is_empty()
            || key != "pin"
            || crate::multihash::decode(pin).is_none()
        {
            return Err("expected witness with a named lang and canonical :pin".into());
        }
        let scope = match target.as_str() {
            "cast" if !d.roles.is_empty() => None,
            "cast" => return Err("cast witness requires roles".into()),
            name if d.defines_performative(name) => Some(name),
            _ => return Err(alloc::format!("undeclared witness target {target}")),
        };
        if scopes
            .insert(
                scope,
                Obligation {
                    language,
                    pin,
                    policy,
                },
            )
            .is_some()
        {
            return Err(alloc::format!("duplicate witness target {target}"));
        }
    }
    Ok(scopes)
}

pub(crate) fn validate(d: &Dialect) -> Result<(), String> {
    obligations(d).map(|_| ())
}

pub fn required(d: &Dialect) -> bool {
    !d.witnesses.is_empty()
}

/// Context-free pipelines cannot authenticate a cast or check profile
/// proofs. Route applicable messages to admission, even under a permissive
/// causal policy. A pinned, unrelated dialect can still use the same agent.
pub fn requires_admission(d: &Dialect, msg: &Message) -> bool {
    if !required(d) {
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

mod statement;
pub use statement::{address, signer, statement, Scope};

/// Only this interface is trusted to interpret a signed policy. The verifier
/// must be deterministic for the agreed dialect and immutable dependencies.
/// A missing input or unsupported policy must never grant admission.
pub trait Verifier {
    fn verify(&self, request: &Request<'_>) -> Verdict;
}

/// Hosts without an interpreter can still store and forward guarded acts.
pub struct Unavailable;
impl Verifier for Unavailable {
    fn verify(&self, _: &Request<'_>) -> Verdict {
        Unknown
    }
}

/// Immutable input for a single call. The host authenticates the envelope
/// before admission. No verifier receives another target's evidence.
#[non_exhaustive]
pub struct Request<'a> {
    pub obligation: Obligation<'a>,
    pub scope: Scope,
    pub signer: &'a str,
    pub simple: &'a Message,
    pub cast: &'a Cast,
    pub statement: &'a str,
    pub evidence: &'a SExpr,
}

/// The sole dispatch used by admission, projection and quorum replay.
/// The root may need both a cast and an act witness. Check both here so
/// an adapter never needs to understand CBCL's conjunction or routing.
pub fn verify(
    d: &Dialect,
    msg: &Message,
    cast: &Cast,
    root: &ContentHash,
    verifier: &dyn Verifier,
) -> Verdict {
    let nomination = crate::role::is_root(msg);
    let outer = match msg {
        Message::Wrapped { params, .. } if nomination => params.get(4),
        _ => None,
    };
    if !required(d) {
        return Verdict::check(outer.is_none());
    }
    if (!d.roles.is_empty() && cast.dialect_pin.as_deref() != Some(dialect_hash(d).as_str()))
        || (nomination && crate::role::parse_root(d, msg).as_ref() != Ok(cast))
    {
        return Invalid;
    }
    let (Some(signer), Ok((simple, act)), Ok(rules)) =
        (signer(d, msg), statement::split_act(msg), obligations(d))
    else {
        return Invalid;
    };
    let Some(verb) = simple.performative() else {
        return Invalid;
    };
    let mut result = Valid;
    for (scope, key, attachment) in [
        (Scope::Cast, None, outer),
        (Scope::Act, Some(verb.name()), act),
    ] {
        if scope == Scope::Cast && !nomination {
            continue;
        }
        let (obligation, evidence) = match (rules.get(&key), attachment) {
            (None, None) => continue,
            (Some(rule), Some(value)) if bounded_attachment(value) => (*rule, value),
            _ => return Invalid,
        };
        let Ok(statement) = statement::challenge(d, msg, &simple, signer, root, scope) else {
            return Invalid;
        };
        result = result.min(verifier.verify(&Request {
            obligation,
            scope,
            signer,
            simple: &simple,
            cast,
            statement: &statement,
            evidence,
        }));
        if result == Invalid {
            break;
        }
    }
    result
}
