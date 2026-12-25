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

/// Read just the scoped obligations. Additional declarations and the
/// expression within a scope belong to the selected policy interpreter.
pub fn obligations(d: &Dialect) -> Result<BTreeMap<Option<&str>, &SExpr>, String> {
    use crate::shape::ShapeRule;
    crate::threads::validate(d)?;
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
        if !xs.first().is_some_and(|h| h.is_symbol("witness")) {
            continue;
        }
        let [_, target, expression] = xs.as_slice() else {
            return Err("malformed witness obligation".into());
        };
        let scope = match target {
            x if x.is_symbol("cast") && !d.roles.is_empty() => None,
            SExpr::List(xs) => match xs.as_slice() {
                [head, SExpr::Atom(Atom::Symbol(name))]
                    if head.is_symbol("act") && d.defines_performative(name) =>
                {
                    Some(name.as_str())
                }
                _ => return Err("witness requires a declared act".into()),
            },
            _ => return Err("witness requires a declared cast or (act name)".into()),
        };
        if scopes.insert(scope, expression).is_some() {
            return Err("duplicate witness scope".into());
        }
    }
    if !d.witnesses.is_empty() && scopes.is_empty() {
        return Err("witness declarations require an obligation".into());
    }
    Ok(scopes)
}

pub(crate) fn validate(d: &Dialect) -> Result<(), String> {
    obligations(d).map(|_| ())
}

pub fn required(d: &Dialect) -> bool {
    !d.witnesses.is_empty() || !d.threads.is_empty()
}

/// Context-free pipelines cannot authenticate a cast or check profile
/// proofs. Route applicable messages to admission, even under a permissive
/// causal policy. A pinned, unrelated dialect can still use the same agent.
pub fn requires_admission(d: &Dialect, msg: &Message) -> bool {
    if crate::threads::hidden(msg) {
        return true;
    }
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

/// The authenticated context and the witness-free act used for its challenge.
/// Constructed only after checking the signed envelope and scope bindings.
#[non_exhaustive]
pub struct Request<'a> {
    pub dialect: &'a Dialect,
    pub message: &'a Message,
    pub cast: &'a Cast,
    pub root: &'a ContentHash,
    pub signer: &'a str,
    pub simple: Message,
    pub cast_evidence: Option<&'a SExpr>,
    pub act_evidence: Option<&'a SExpr>,
    obligations: BTreeMap<Option<&'a str>, &'a SExpr>,
}

#[derive(Debug, Clone, Copy)]
pub enum EnvelopeError {
    MissingAttachment(Scope),
    Malformed(&'static str),
}

impl<'a> Request<'a> {
    /// All checked scope declarations in the dialect, including those for
    /// other verbs. The cast uses `None` and acts use `Some(verb)`.
    pub fn obligations(&self) -> &BTreeMap<Option<&'a str>, &'a SExpr> {
        &self.obligations
    }

    pub fn statement(&self, scope: Scope) -> Result<String, Verdict> {
        statement::challenge(
            self.dialect,
            self.message,
            &self.simple,
            self.signer,
            self.root,
            scope,
        )
    }

    /// None is the identity gate for an ordinary dialect. A guarded act
    /// always goes through a verifier, even without an act-local attachment.
    pub fn prepare(
        d: &'a Dialect,
        msg: &'a Message,
        cast: &'a Cast,
        root: &'a ContentHash,
    ) -> Result<Option<Self>, EnvelopeError> {
        use EnvelopeError::*;
        let (inner, _) = crate::threads::split(msg);
        let wrapper = match inner {
            Message::Wrapped {
                wrapper: WrapperType::WithRoles,
                params,
                ..
            } => Some(params),
            _ => None,
        };
        let outer = wrapper.and_then(|p| p.get(4));
        if !required(d) {
            return if outer.is_some() || crate::threads::hidden(msg) {
                Err(Malformed("unexpected cast witness or thread binding"))
            } else {
                Ok(None)
            };
        }
        if crate::threads::hidden(msg) && crate::state::wire_address(msg) != root.0 {
            return Err(Malformed("thread root address does not match"));
        }
        if !d.roles.is_empty() && cast.dialect_pin.as_deref() != Some(dialect_hash(d).as_str()) {
            return Err(Malformed("cast dialect pin does not match"));
        }
        if crate::threads::is_root(msg) && crate::threads::parse_root(d, msg).as_ref() != Ok(cast) {
            return Err(Malformed("sealed cast does not match"));
        }
        // parse_root has already checked the outer thread bindings.
        let signer = signer(d, inner).ok_or(Malformed("missing signer"))?;
        let (simple, act) = statement::split_act(msg)
            .map_err(|_| Malformed("malformed act or duplicate attachment"))?;
        let verb = simple
            .performative()
            .ok_or(Malformed("missing performative"))?;
        let rules = obligations(d).map_err(|_| Malformed("invalid dialect witness declaration"))?;
        for (scope, key, attachment) in [
            (Scope::Cast, None, outer),
            (Scope::Act, Some(verb.name()), act),
        ] {
            if scope == Scope::Cast && wrapper.is_none() {
                continue;
            }
            match (rules.contains_key(&key), attachment) {
                (false, Some(_)) => return Err(Malformed("unexpected witness attachment")),
                (true, None) => return Err(MissingAttachment(scope)),
                (true, Some(value)) if !bounded_attachment(value) => {
                    return Err(Malformed("oversized witness attachment"))
                }
                _ => (),
            }
        }
        Ok(Some(Self {
            dialect: d,
            message: msg,
            cast,
            root,
            signer,
            simple,
            cast_evidence: outer,
            act_evidence: act,
            obligations: rules,
        }))
    }
}

/// The sole dispatch used by admission, projection and quorum replay.
pub fn verify(
    d: &Dialect,
    msg: &Message,
    cast: &Cast,
    root: &ContentHash,
    verifier: &dyn Verifier,
) -> Verdict {
    match Request::prepare(d, msg, cast, root) {
        Ok(None) => Valid,
        Ok(Some(request)) => verifier.verify(&request),
        Err(_) => Invalid,
    }
}
