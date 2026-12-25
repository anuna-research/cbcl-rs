//! Lower witness source to the existing signed S-expressions. This pass also
//! runs for hosts that forward a dialect without installing an interpreter.
//! Only CBCL argument positions are expressions. Adapter declarations,
//! theory propositions, set members and evidence are data.
use alloc::{collections::BTreeMap, format, string::String, vec};
use cbcl_core::sexpr::{Atom, SExpr};

type Result<T> = core::result::Result<T, String>;

#[derive(Clone, Copy)]
enum Kind {
    Predicate,
    Theory,
}

fn symbol(name: &str) -> SExpr {
    SExpr::Atom(Atom::Symbol(name.into()))
}

pub(super) fn lower(declarations: &mut [SExpr]) -> Result<()> {
    if declarations.is_empty() {
        return Ok(());
    }
    // Both the input and the expanded canonical form must fit the limits.
    #[cfg(feature = "witness")]
    cbcl_witness::check_source_syntax(declarations)?;
    #[cfg(not(feature = "witness"))]
    if !cbcl_core::witness::bounded(declarations, 2048, 131072) {
        return Err("resource-limit: witness declaration size".into());
    }
    let mut names = BTreeMap::new();
    for declaration in declarations.iter_mut() {
        let SExpr::List(items) = declaration else {
            continue;
        };
        let (name, kind, body) = match items.as_mut_slice() {
            [op, SExpr::Atom(Atom::Symbol(name)), _, body] if op.is_symbol("predicate") => {
                (name, Kind::Predicate, body)
            }
            [op, SExpr::Atom(Atom::Symbol(name)), body] if op.is_symbol("theory") => {
                (name, Kind::Theory, body)
            }
            _ => continue,
        };
        names.insert(name.clone(), kind);
        language(body)?;
    }
    // Resolve forward declarations before choosing between terms and a goal.
    for declaration in declarations {
        let SExpr::List(items) = declaration else {
            continue;
        };
        let [head, target, body] = items.as_mut_slice() else {
            continue;
        };
        if !head.is_symbol("witness") {
            continue;
        }
        let SExpr::Atom(Atom::Symbol(name)) = target else {
            // Canonical (act verb) terms already distinguish keywords from reads.
            continue;
        };
        let act = name != "cast";
        if act {
            *target = SExpr::List(vec![symbol("act"), symbol(name)]);
        }
        rule(body, &names, act)?;
    }
    Ok(())
}

fn language(body: &mut SExpr) -> Result<()> {
    let SExpr::List(items) = body else {
        return Ok(());
    };
    let [lang, _, SExpr::Atom(Atom::Keyword(_)), ..] = items.as_slice() else {
        return Ok(());
    };
    if !lang.is_symbol("lang") {
        return Ok(());
    }
    let [_, _, SExpr::Atom(Atom::Keyword(pin)), digest, SExpr::Atom(Atom::Keyword(fuel)), budget, ..] =
        items.as_slice()
    else {
        return Err("expected (lang adapter :pin digest :fuel units ...)".into());
    };
    if pin != "pin" || fuel != "fuel" {
        return Err("expected :pin followed by :fuel".into());
    }
    let header = SExpr::List(vec![symbol("semantics"), digest.clone(), budget.clone()]);
    items.splice(2..6, [header]);
    for input in &mut items[3..] {
        let SExpr::List(xs) = input else { continue };
        let [from, SExpr::List(source), _] = xs.as_mut_slice() else {
            continue;
        };
        let [thread, _, _, SExpr::List(selector)] = source.as_mut_slice() else {
            continue;
        };
        let [at, pin] = selector.as_mut_slice() else {
            continue;
        };
        if from.is_symbol("from")
            && thread.is_symbol("thread")
            && at.is_symbol("at")
            && matches!(pin, SExpr::Atom(Atom::Keyword(_)))
        {
            term(pin, true)?;
        }
    }
    Ok(())
}

fn rule(expr: &mut SExpr, names: &BTreeMap<String, Kind>, act: bool) -> Result<()> {
    let SExpr::List(xs) = expr else { return Ok(()) };
    let [SExpr::Atom(Atom::Symbol(op)), args @ ..] = xs.as_mut_slice() else {
        return Ok(());
    };
    match (op.as_str(), args) {
        ("all" | "any", children) => {
            for child in children {
                rule(child, names, act)?;
            }
        }
        ("every", [_, _, child]) => rule(child, names, act)?,
        ("distinct", [_, _, x]) | ("member", [x, _]) => term(x, act)?,
        ("=", [left, right]) => {
            term(left, act)?;
            term(right, act)?;
        }
        // A legacy call reads bare keywords as literals. Never give a flat
        // act target two possible interpretations for the same argument.
        ("verify", _) if act => {
            return Err("call the predicate or theory directly in (witness verb ...)".into())
        }
        ("verify", _) => (),
        (name, args) => {
            match names.get(name) {
                Some(Kind::Predicate) => {
                    for arg in args {
                        term(arg, act)?;
                    }
                }
                Some(Kind::Theory) => (),
                // Leave unknown operators to the configured interpreter.
                None => return Ok(()),
            }
            xs.insert(0, symbol("verify"));
        }
    }
    Ok(())
}

fn term(x: &mut SExpr, act: bool) -> Result<()> {
    match x {
        SExpr::Atom(Atom::Keyword(key)) => {
            if !act
                || key == "witness"
                || cbcl_core::state::ROUTING_KEYWORDS.contains(&key.as_str())
            {
                return Err(format!(":{key} is not an application field in this scope"));
            }
            *x = SExpr::List(vec![symbol("content"), x.clone()]);
        }
        SExpr::List(xs) => match xs.as_slice() {
            [op, scope, leaf] if op.is_symbol("context") && scope.is_symbol("act") => {
                *x = if leaf.is_symbol("signer") {
                    symbol("sender")
                } else if act && leaf.is_symbol("content") {
                    SExpr::List(vec![symbol("content")])
                } else {
                    return Err(
                        "expected (context act signer) or act-only (context act content)".into(),
                    );
                };
            }
            [op, k @ SExpr::Atom(Atom::Keyword(_))] if op.is_symbol("literal") => {
                *x = k.clone();
            }
            _ => (),
        },
        _ => (),
    }
    Ok(())
}
