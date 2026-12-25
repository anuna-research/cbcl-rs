//! Query variables read typed data from the authenticated request. The values
//! go straight to tuple interning. No field is parsed as Spindle source.
use cbcl_core::{
    keyword,
    message::Message,
    sexpr::{Atom, SExpr},
    shape::TypeConstraint,
};
use cbcl_witness_wasm::{abi::Request, inspection::CheckContext, Scope};

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Sort {
    Symbol,
    Integer,
    String,
    Bool,
    Keyword,
    Decimal,
    Float,
    Any,
}

impl Sort {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "symbol" => Self::Symbol,
            "integer" => Self::Integer,
            "string" => Self::String,
            "bool" => Self::Bool,
            "keyword" => Self::Keyword,
            "decimal" => Self::Decimal,
            "float" => Self::Float,
            "any" => Self::Any,
            _ => return None,
        })
    }

    pub fn of(a: &Atom) -> Self {
        match a {
            Atom::Symbol(_) => Self::Symbol,
            Atom::Num(_) => Self::Integer,
            Atom::Str(_) => Self::String,
            Atom::Bool(_) => Self::Bool,
            Atom::Keyword(_) => Self::Keyword,
            Atom::Decimal(_) => Self::Decimal,
            Atom::Float(_) => Self::Float,
        }
    }

    pub fn accepts(self, a: &Atom) -> bool {
        (self == Self::Any || self == Self::of(a))
            && match a {
                Atom::Symbol(s) | Atom::Keyword(s) => !s.is_empty() && s.len() <= 4096,
                Atom::Str(s) => s.len() <= 4096,
                Atom::Decimal(n) => n.as_str().len() <= 4096,
                Atom::Num(_) | Atom::Bool(_) | Atom::Float(_) => true,
            }
    }
}

// Consume entire pairs so keyword-valued fields cannot introduce new keys.
// Reject duplicate selections even for a programmatically constructed act.
fn field(message: &Message, name: &str) -> Option<Atom> {
    let Message::Simple { params, .. } = message else {
        return None;
    };
    let mut found = None;
    let mut iter = params.iter();
    while let Some(param) = iter.next() {
        if let SExpr::Atom(Atom::Keyword(key)) = param {
            let value = iter.next()?;
            if key == name && found.replace(value).is_some() {
                return None;
            }
        }
    }
    match found? {
        SExpr::Atom(a) => Some(a.clone()),
        SExpr::List(_) => None,
    }
}

// Both entry points resolve exactly the same names. Static checking can
// reject an impossible source without constructing a fictitious live act.
enum Source<'a> {
    Signer,
    Recipient,
    Thread,
    Field(&'a str),
}

fn source(slot: &str, scope: Scope) -> Option<Source<'_>> {
    Some(match slot.strip_prefix('?')? {
        "signer" => Source::Signer,
        _ if scope == Scope::Cast => return None,
        "recipient" => Source::Recipient,
        "thread" => Source::Thread,
        name => {
            let key = name.strip_prefix("field.").unwrap_or(name);
            if !keyword::application_field(key) {
                return None;
            }
            Source::Field(key)
        }
    })
}

fn compatible(ty: &TypeConstraint, sort: Sort) -> bool {
    use TypeConstraint as T;
    let actual = match ty {
        T::String | T::Hlc => Sort::String,
        T::Symbol | T::AgentKey => Sort::Symbol,
        T::Integer | T::Nonnegative => Sort::Integer,
        T::Keyword => Sort::Keyword,
        T::Bool => Sort::Bool,
        T::Decimal => Sort::Decimal,
        T::Float => Sort::Float,
        T::Number => {
            return matches!(
                sort,
                Sort::Any | Sort::Integer | Sort::Decimal | Sort::Float
            )
        }
        T::List => return false,
        T::Contract(_) => return true,
    };
    sort == Sort::Any || sort == actual
}

pub(super) fn check(ctx: &CheckContext, slot: &str, sort: Sort) -> Result<(), String> {
    let scope = if ctx.target.is_some() {
        Scope::Act
    } else {
        Scope::Cast
    };
    let Some(src) = source(slot, scope) else {
        return Err(format!(
            "{slot} is reserved or unavailable in {scope:?} scope"
        ));
    };
    let expected = match src {
        Source::Signer | Source::Recipient => Sort::Symbol,
        Source::Thread => Sort::String,
        Source::Field(key) => {
            for (name, ty) in &ctx.fields {
                if name == key && !compatible(ty, sort) {
                    return Err(format!("{slot} expects {sort:?}, but :{key} has type {ty}"));
                }
            }
            // A dialect can leave a field unconstrained. Check its value at runtime.
            return Ok(());
        }
    };
    if sort != Sort::Any && sort != expected {
        return Err(format!(
            "{slot} expects {sort:?}, but supplies {expected:?}"
        ));
    }
    Ok(())
}

pub(super) fn bind(request: &Request, slot: &str, sort: Sort) -> Option<Atom> {
    let act = &request.simple;
    let value = match source(slot, request.scope)? {
        Source::Signer => Atom::Symbol(request.signer.clone()),
        Source::Recipient => Atom::Symbol(act.recipient()?.into()),
        Source::Thread => Atom::Str(act.thread()?.into()),
        Source::Field(name) => field(act, name)?,
    };
    sort.accepts(&value).then_some(value)
}
