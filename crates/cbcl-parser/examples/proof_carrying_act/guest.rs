//! A shortest-path certificate for a directed graph with nonnegative costs.
//! Each reader checks only the submitted edges, route and vertex labels.
use cbcl_core::sexpr::{Atom, SExpr};
use cbcl_witness_wasm::{abi::Request, Verdict};

cbcl_witness_wasm::witness_adapter!(run, report);
pub fn run(request: Request) -> Verdict {
    let SExpr::List(parameters) = &request.goal else {
        return Verdict::Invalid;
    };
    let [program, input, output] = parameters.as_slice() else {
        return Verdict::Invalid;
    };
    if request.name != "route-certificate-v1"
        || !request.input_names.is_empty()
        || !request.declarations.is_empty()
        || !program.is_symbol("program")
        || !input.is_symbol("input")
        || !output.is_symbol("output")
    {
        return Verdict::Invalid;
    }
    let Some(call) = &request.call else {
        return Verdict::Valid;
    };
    let valid = valid_route(call).is_some();
    if !valid {
        report(1);
    }
    Verdict::check(valid)
}

fn index(x: &SExpr) -> Option<usize> {
    let SExpr::Atom(Atom::Num(i)) = x else {
        return None;
    };
    let i = usize::try_from(*i).ok()?;
    (i < 256).then_some(i)
}

fn valid_route(c: &cbcl_witness_wasm::abi::Call) -> Option<()> {
    let program = c.bindings.get("program")?;
    let SExpr::List(graph) = c.bindings.get("input")? else {
        return None;
    };
    let SExpr::Atom(Atom::Num(output)) = c.bindings.get("output")? else {
        return None;
    };
    if !program.is_symbol("shortest-path") {
        return None;
    }
    let [n, edges @ ..] = graph.as_slice() else {
        return None;
    };
    let n = index(n)?;
    let SExpr::List(proof) = c.evidence.as_ref()? else {
        return None;
    };
    let [tag, SExpr::Atom(Atom::Str(statement)), SExpr::List(path), SExpr::List(labels)] =
        proof.as_slice()
    else {
        return None;
    };
    if !tag.is_symbol("route")
        || statement != &c.statement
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
