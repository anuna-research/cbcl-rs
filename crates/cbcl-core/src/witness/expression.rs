//! Operators only have meaning between language calls. Policies are opaque.
use super::{Atom, Obligation, SExpr, Verdict};
use alloc::{string::String, vec, vec::Vec};

/// Bound the number of separately metered invocations for a single target.
pub const MAX_CALLS: usize = 16;

/// One expression for an act or a cast. The signed tree fixes evidence order.
#[derive(Debug)]
pub enum Expression<'a> {
    Lang(Obligation<'a>),
    And(Vec<Self>),
    Or(Vec<Self>),
}

impl<'a> Expression<'a> {
    // Call only after bounding the entire declaration forest, including depth.
    pub(super) fn parse(form: &'a SExpr, remaining: &mut usize) -> Result<Self, String> {
        let SExpr::List(xs) = form else {
            return Err("expected a witness expression (lang ...), (and ...) or (or ...)".into());
        };
        match xs.as_slice() {
            [op, children @ ..] if op.is_symbol("and") || op.is_symbol("or") => {
                if children.is_empty() {
                    return Err("witness and/or requires at least one operand".into());
                }
                let children = children
                    .iter()
                    .map(|x| Self::parse(x, remaining))
                    .collect::<Result<_, _>>()?;
                Ok(if op.is_symbol("and") {
                    Self::And(children)
                } else {
                    Self::Or(children)
                })
            }
            [lang, SExpr::Atom(Atom::Symbol(language)), SExpr::Atom(Atom::Keyword(key)), SExpr::Atom(Atom::Str(pin)), policy @ ..]
                if lang.is_symbol("lang")
                    && !language.is_empty()
                    && key == "pin"
                    && crate::multihash::decode(pin).is_some() =>
            {
                *remaining = remaining.checked_sub(1).ok_or_else(|| {
                    alloc::format!("resource-limit: at most {MAX_CALLS} witness calls per target")
                })?;
                Ok(Self::Lang(Obligation {
                    language,
                    pin,
                    policy,
                }))
            }
            [op, ..] if op.is_symbol("lang") => {
                Err("expected (lang name :pin \"digest\" ...) with a canonical pin".into())
            }
            _ => Err("expected (lang ...), (and ...) or (or ...) in witness expression".into()),
        }
    }

    /// Every pinned call, including repeated packages, in source order.
    pub fn leaves(&self) -> impl Iterator<Item = Obligation<'a>> + '_ {
        let mut stack = vec![self];
        core::iter::from_fn(move || loop {
            match stack.pop()? {
                Self::Lang(call) => return Some(*call),
                Self::And(xs) | Self::Or(xs) => stack.extend(xs.iter().rev()),
            }
        })
    }

    /// Validate the complete attachment before dispatch. An invalid envelope
    /// cannot be repaired by a successful alternative.
    pub(super) fn accepts_shape(&self, evidence: &SExpr) -> bool {
        match (self, evidence) {
            (Self::Lang(_), _) => true,
            (Self::And(xs) | Self::Or(xs), SExpr::List(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.accepts_shape(y))
            }
            _ => false,
        }
    }

    /// Strong Kleene fold on a shape-checked attachment. Unknown cannot
    /// terminate either operation. The decisive result can skip later calls.
    pub(super) fn evaluate(
        &self,
        evidence: &SExpr,
        run: &impl Fn(Obligation<'a>, &SExpr) -> Verdict,
    ) -> Verdict {
        use Verdict::*;
        let (xs, mut result, decisive) = match self {
            Self::Lang(call) => return run(*call, evidence),
            Self::And(xs) => (xs, Valid, Invalid),
            Self::Or(xs) => (xs, Invalid, Valid),
        };
        let SExpr::List(ys) = evidence else {
            return Invalid;
        };
        for (child, value) in xs.iter().zip(ys) {
            let verdict = child.evaluate(value, run);
            if verdict == decisive {
                return decisive;
            }
            if verdict == Unknown {
                result = Unknown;
            }
        }
        result
    }
}
