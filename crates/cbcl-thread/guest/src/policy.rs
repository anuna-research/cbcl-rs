//! Policy syntax belongs entirely to this package.
use super::*;
use cbcl_core::{
    keyword, multihash,
    shape::TypeConstraint,
    state::{fold, Value},
};

pub enum Root<'a> {
    Fixed(&'a str),
    Selected { field: &'a str, opener: &'a str },
}

pub struct Policy<'a> {
    pub dialect: &'a str,
    pub root: Root<'a>,
    pub query: Query<'a>,
}
pub enum Query<'a> {
    Exists(&'a str, &'a str, &'a Atom),
    Member(&'a str, &'a Atom),
    Equal(&'a str, &'a Atom),
}

fn term(atom: &Atom) -> bool {
    match atom {
        Atom::Symbol(s) => matches!(s.as_str(), "?signer" | "?statement") || s.starts_with('@'),
        Atom::Str(_) | Atom::Num(_) | Atom::Bool(_) => true,
        _ => false,
    }
}

pub fn parse<'a>(name: &str, forms: &'a [SExpr], cast: bool) -> Result<Policy<'a>, &'static str> {
    use Atom::{Keyword, Str, Symbol};
    use SExpr::{Atom as A, List as L};
    if name != "cbcl" {
        return Err("expected language cbcl");
    }
    let [L(form)] = forms else {
        return Err("expected one verify call");
    };
    let [verify, L(d), L(r), L(q)] = form.as_slice() else {
        return Err("expected (verify (dialect hash) (root selector) query)");
    };
    if !verify.is_symbol("verify") {
        return Err("expected verify");
    }
    let dialect = match d.as_slice() {
        [op, A(Str(pin))] if op.is_symbol("dialect") && multihash::decode(pin).is_some() => pin,
        _ => return Err("dialect needs a canonical content hash"),
    };
    let root = match r.as_slice() {
        [op, A(Str(pin))] if op.is_symbol("root") && multihash::decode(pin).is_some() => {
            Root::Fixed(pin)
        }
        [op, A(Keyword(field)), L(by)]
            if op.is_symbol("root") && !cast && keyword::application_field(field) =>
        {
            match by.as_slice() {
                [signed, A(Symbol(opener))]
                    if signed.is_symbol("signed-by") && super::public_key(opener).is_some() =>
                {
                    Root::Selected { field, opener }
                }
                _ => return Err("a selected root requires (signed-by @ed25519-key)"),
            }
        }
        _ => return Err("expected a root hash, or an act field with a trusted opener"),
    };
    let query = match q.as_slice() {
        [op, L(pattern)] if op.is_symbol("exists") => match pattern.as_slice() {
            [A(Symbol(verb)), A(Keyword(field)), A(v)]
                if keyword::application_field(field) && term(v) =>
            {
                Query::Exists(verb, field, v)
            }
            _ => return Err("expected (exists (verb :field term))"),
        },
        [op, A(Symbol(field)), A(v)] if op.is_symbol("member") && term(v) => {
            Query::Member(field, v)
        }
        [op, L(get), A(v)] if op.is_symbol("=") && term(v) => match get.as_slice() {
            [value, A(Symbol(field))] if value.is_symbol("value") => Query::Equal(field, v),
            _ => return Err("expected (= (value field) term)"),
        },
        _ => return Err("expected exists, member or scalar equality"),
    };
    Ok(Policy {
        dialect,
        root,
        query,
    })
}

impl<'a> Root<'a> {
    pub fn resolve(&self, simple: &'a Message) -> Option<(&'a str, Option<&'a str>)> {
        match self {
            Root::Fixed(digest) => Some((digest, None)),
            Root::Selected { field, opener } => {
                let SExpr::Atom(Atom::Str(digest)) = get(simple, field)? else {
                    return None;
                };
                multihash::decode(digest)?;
                Some((digest, Some(opener)))
            }
        }
    }
}

// Consume complete pairs, even when a value itself is a keyword.
fn get<'a>(simple: &'a Message, field: &str) -> Option<&'a SExpr> {
    let Message::Simple { params, .. } = simple else {
        return None;
    };
    let mut iter = params.iter();
    let mut found = None;
    while let Some(item) = iter.next() {
        if let SExpr::Atom(Atom::Keyword(key)) = item {
            let value = iter.next()?;
            if key == field && found.replace(value).is_some() {
                return None;
            }
        }
    }
    found
}

fn bind(v: &Atom, ctx: &Context<'_>) -> Atom {
    match v {
        Atom::Symbol(s) if s == "?signer" => Atom::Symbol(ctx.signer.into()),
        Atom::Symbol(s) if s == "?statement" => Atom::Str(ctx.statement.into()),
        other => other.clone(),
    }
}

fn equals(value: &Value, expected: &Atom) -> bool {
    match (value, expected) {
        (Value::AgentKey(k), Atom::Symbol(sym)) => k.0 == *sym,
        (Value::Str(a), Atom::Str(b)) => a == b,
        (Value::Int(a), Atom::Num(b)) => *a == i128::from(*b),
        (Value::Bool(a), Atom::Bool(b)) => a == b,
        _ => false,
    }
}

impl Query<'_> {
    pub fn holds(&self, ctx: &Context<'_>, d: &Dialect, acts: &[Act]) -> bool {
        let field = match self {
            Query::Exists(verb, key, term) => {
                let expected = SExpr::Atom(bind(term, ctx));
                return acts
                    .iter()
                    .skip(1)
                    .any(|a| a.verb == *verb && get(a.simple(), key) == Some(&expected));
            }
            Query::Member(f, _) | Query::Equal(f, _) => *f,
        };
        let Some(state) = &d.state else { return false };
        let values = fold(state, d.causal_protocol.as_ref(), acts);
        let Some((_, value)) = values.iter().find(|(k, _)| k == field) else {
            return false;
        };
        match (self, value) {
            (Query::Member(_, v), Value::Set(members)) => {
                let expected = bind(v, ctx);
                members.iter().any(|val| equals(val, &expected))
            }
            (Query::Equal(_, v), scalar) => equals(scalar, &bind(v, ctx)),
            _ => false,
        }
    }
}

pub fn check(ctx: &CheckContext, forms: &[SExpr]) -> Result<(), String> {
    let rule = parse(&ctx.language.name, forms, ctx.target.is_none())?;
    if let Root::Selected { field, .. } = rule.root {
        if ctx
            .fields
            .iter()
            .any(|(key, ty)| key == field && *ty != TypeConstraint::String)
        {
            return Err(format!(
                ":{field} must be a string containing the root address"
            ));
        }
    }
    Ok(())
}

pub fn describe(ctx: &DescribeContext, topic: Option<&str>) -> Result<Description, String> {
    if ctx.name != "cbcl" {
        return Err("expected language cbcl".into());
    }
    let entries:Description=[
        ("verify","(verify (dialect hash) (root selector) query) checks one historical, signed CBCL transcript. No freshness claim."),
        ("root","Pin a sealed nomination address, or use (root :registry (signed-by @key)) to select a signed act field under a trusted opener."),
        ("witness","(transcript definition (root signature) (act signature) ...) uses detached Ed25519 signatures in unpadded base64url."),
        ("context","?signer is the authenticated caller. ?statement is the witness-free proposal challenge."),
        ("exists","(exists (verb :field term)) requires an admitted source act with this typed field."),
        ("member","(member field term) reads a set from the admitted source history."),
        ("=","(= (value field) term) checks a scalar in the supplied historical cut."),
    ].into_iter().filter(|(key,_)|topic.is_none()||topic==Some(*key)).map(|(k,v)|(k.into(),v.into())).collect();
    if entries.is_empty() {
        Err("unknown CBCL verifier topic".into())
    } else {
        Ok(entries)
    }
}
