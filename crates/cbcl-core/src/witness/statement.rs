use super::*;
use crate::{canonical::canonical_encode, multihash};
use sha2::{Digest, Sha256};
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
                    let SExpr::Atom(Atom::Symbol(key)) = params.first()? else {
                        return None;
                    };
                    found = Some(key.as_str());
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

// Message parameters may interleave positional arguments and keyword pairs.
// Never treat a keyword in value position as an attachment.
pub(super) fn split_act(msg: &Message) -> Result<(Message, Option<&SExpr>), Verdict> {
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
            if k == crate::keyword::SIGNER {
                return Err(Invalid);
            }
            if k == crate::keyword::WITNESS {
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
pub(super) fn challenge(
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
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum Scope {
    Cast,
    Act,
}
