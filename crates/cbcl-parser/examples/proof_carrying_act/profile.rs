//! A shortest-path certificate for a directed graph with nonnegative costs.
//! Each reader checks only the submitted edges, route and vertex labels.
use cbcl_core::{
    sexpr::{Atom, SExpr},
    witness::{Check, Profiles, Verdict},
};

pub struct Routes;

impl Profiles for Routes {
    fn verify(&self, request: &Check<'_>) -> Verdict {
        if request.profile != "route-certificate-v1" {
            return Verdict::Unknown;
        }
        Verdict::check(valid_route(request).is_some())
    }
}

fn index(x: &SExpr) -> Option<usize> {
    let SExpr::Atom(Atom::Num(i)) = x else {
        return None;
    };
    let i = usize::try_from(*i).ok()?;
    (i < 256).then_some(i)
}

fn valid_route(c: &Check<'_>) -> Option<()> {
    let [program, SExpr::List(graph), SExpr::Atom(Atom::Num(output))] = c.arguments else {
        return None;
    };
    if !c.options.is_empty() || !program.is_symbol("shortest-path") {
        return None;
    }
    let [n, edges @ ..] = graph.as_slice() else {
        return None;
    };
    let n = index(n)?;
    let SExpr::List(proof) = c.evidence else {
        return None;
    };
    let [tag, SExpr::Atom(Atom::Str(statement)), SExpr::List(path), SExpr::List(labels)] =
        proof.as_slice()
    else {
        return None;
    };
    if !tag.is_symbol("route")
        || statement != c.statement
        || n < 2
        || labels.len() != n
        || labels
            .iter()
            .any(|d| !matches!(d,SExpr::Atom(Atom::Num(x)) if *x>=0))
        || path.len() >= n
    {
        return None;
    }
    let label = |v: usize| match labels.get(v)? {
        SExpr::Atom(Atom::Num(d)) => Some(*d),
        _ => None,
    };
    if label(0)? != 0 || label(n - 1)? != *output {
        return None;
    }

    // Every edge bounds the increase in the label by its cost. Summing
    // along any route proves the destination label is a lower bound.
    let mut checked = Vec::new();
    for edge in edges {
        let SExpr::List(row) = edge else { return None };
        let [src, dst, SExpr::Atom(Atom::Num(cost))] = row.as_slice() else {
            return None;
        };
        let (u, v) = (index(src)?, index(dst)?);
        if *cost < 0 || label(v)? - label(u)? > *cost {
            return None;
        }
        checked.push((u, v, *cost));
    }

    // The selected edge indices must exhibit a route attaining the bound.
    let (mut at, mut total) = (0, 0_i64);
    for edge in path {
        let &(u, v, cost) = checked.get(index(edge)?)?;
        if at != u {
            return None;
        }
        at = v;
        total = total.checked_add(cost)?;
    }
    (at == n - 1 && total == *output).then_some(())
}
