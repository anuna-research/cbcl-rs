//! Query variables read typed data from the authenticated request. The values
//! go straight to tuple interning. No field is parsed as Spindle source.
use cbcl_core::{
    keyword,
    message::Message,
    sexpr::{Atom, SExpr},
};
use cbcl_witness_wasm::{abi::Request, Scope};

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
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
    if !keyword::application_field(name) {
        return None;
    }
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

pub(super) fn bind(request: &Request, slot: &str, sort: Sort) -> Option<Atom> {
    let act = &request.simple;
    let value = match slot.strip_prefix('?')? {
        "signer" => Atom::Symbol(request.signer.clone()),
        _ if request.scope != Scope::Act => return None,
        "recipient" => Atom::Symbol(act.recipient()?.into()),
        "thread" => Atom::Str(act.thread()?.into()),
        name => field(act, name.strip_prefix("field.").unwrap_or(name))?,
    };
    sort.accepts(&value).then_some(value)
}
