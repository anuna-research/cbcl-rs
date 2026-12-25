//! Ground a finite SPL fragment without serializing a user value as SPL.
//! Predicate tuples are interned per evaluation. Only bounded local IDs
//! reach Spindle's interner, so keys cannot inject terms, rules or modes.
use crate::bindings::{bind, Sort};
use cbcl_core::sexpr::{Atom, SExpr};
use cbcl_witness_wasm::{abi::Request, inspection::CheckContext, Verdict};
use spindle_core::{
    literal::Literal,
    mode::Mode,
    rule::{Rule, RuleType},
    theory::Theory,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
const MAX_RULES: usize = 256;
const MAX_EDGES: usize = 2048;
const MAX_ARITY: usize = 8;

fn sym(x: &SExpr) -> Result<&str> {
    match x {
        SExpr::Atom(Atom::Symbol(s)) if !s.is_empty() && s.len() <= 256 => Ok(s),
        _ => Err("expected SPL symbol of at most 256 bytes".into()),
    }
}
fn name(x: &SExpr) -> Result<&str> {
    let s = sym(x)?;
    if s.starts_with('?') {
        return Err("SPL name cannot be a variable".into());
    }
    Ok(s)
}
fn list(x: &SExpr) -> Result<&[SExpr]> {
    match x {
        SExpr::List(xs) => Ok(xs),
        _ => Err("expected SPL list".into()),
    }
}
fn form(x: &SExpr) -> Result<(&str, &[SExpr])> {
    let (head, rest) = list(x)?.split_first().ok_or("empty SPL form")?;
    Ok((name(head)?, rest))
}

type Signature<'a> = BTreeMap<&'a str, Vec<Sort>>;
type Vars<'a> = BTreeMap<&'a str, Sort>;

#[derive(Clone)]
enum Arg<'a> {
    Constant(Atom),
    Variable(&'a str),
}

struct Pattern<'a> {
    functor: &'a str,
    args: Vec<Arg<'a>>,
    mode: Mode,
    negative: bool,
}

fn predicate_name(x: &SExpr) -> Result<&str> {
    check_predicate(name(x)?)
}

fn check_predicate(n: &str) -> Result<&str> {
    if matches!(
        n,
        "and"
            | "not"
            | "may"
            | "must"
            | "forbidden"
            | "predicate"
            | "given"
            | "always"
            | "normally"
            | "except"
            | "prefer"
            | "from"
            | "claims"
            | "bind"
            | "agg"
            | "during"
            | "+"
            | "-"
            | "*"
            | "/"
            | "div"
            | "rem"
            | "abs"
            | "min"
            | "max"
            | "**"
            | "="
            | "!="
            | "<"
            | ">"
            | "<="
            | ">="
    ) {
        return Err(format!("reserved SPL predicate {n}"));
    }
    Ok(n)
}

fn signature<'a>(args: &'a [SExpr], sig: &mut Signature<'a>) -> Result<()> {
    let [pred, params] = args else {
        return Err("expected (predicate name ((arg sort) ...))".into());
    };
    let pred = predicate_name(pred)?;
    let mut names = BTreeSet::new();
    let mut sorts = vec![];
    for param in list(params)? {
        let [id, ty] = list(param)? else {
            return Err("expected (name sort)".into());
        };
        if !names.insert(name(id)?) {
            return Err("duplicate SPL parameter".into());
        }
        let name = sym(ty)?;
        sorts.push(Sort::parse(name).ok_or_else(|| format!("unsupported Spindle sort {name}"))?);
    }
    if sorts.len() > MAX_ARITY || sig.insert(pred, sorts).is_some() {
        return Err(format!("invalid or duplicate predicate {pred}"));
    }
    Ok(())
}

fn unary<'a>(x: &'a SExpr, op: &str) -> Option<&'a SExpr> {
    match x {
        SExpr::List(xs) => match xs.as_slice() {
            [h, v] if h.is_symbol(op) => Some(v),
            _ => None,
        },
        _ => None,
    }
}

fn pattern<'a>(x: &'a SExpr, sig: &mut Signature<'a>, vars: &mut Vars<'a>) -> Result<Pattern<'a>> {
    let outer = unary(x, "not");
    let x = outer.unwrap_or(x);
    let (mut mode, inner) = if let Some(lit) = unary(x, "may") {
        (Mode::permission(), lit)
    } else if let Some(lit) = unary(x, "must") {
        (Mode::obligation(), lit)
    } else if let Some(lit) = unary(x, "forbidden") {
        (Mode::forbidden(), lit)
    } else {
        (Mode::empty(), x)
    };
    mode.negation = outer.is_some() && !mode.is_empty();
    let neg = unary(inner, "not");
    if mode.is_empty() && neg.is_some() {
        return Err("nested SPL negation".into());
    }
    let negative = neg.is_some() || (mode.is_empty() && outer.is_some());
    let atom = neg.unwrap_or(inner);
    let (op, params) = match atom {
        SExpr::List(xs) => xs.split_first().ok_or("empty SPL literal")?,
        _ => (atom, &[][..]),
    };
    let functor = predicate_name(op)?;
    if params.len() > MAX_ARITY {
        return Err("SPL arity limit exceeded".into());
    }
    let types = sig
        .entry(functor)
        .or_insert_with(|| vec![Sort::Any; params.len()]);
    if params.len() != types.len() {
        return Err(format!("inconsistent arity of {functor}"));
    }
    let mut args = Vec::new();
    for (value, sort) in params.iter().zip(types) {
        let SExpr::Atom(a) = value else {
            return Err("nested SPL term".into());
        };
        if let Atom::Symbol(v) = a {
            if v.starts_with('?') {
                if v.len() < 2 || v.len() > 256 {
                    return Err("invalid SPL variable".into());
                }
                let old = vars.entry(v).or_insert(*sort);
                if *old == Sort::Any {
                    *old = *sort;
                }
                if *sort != Sort::Any && *sort != *old {
                    return Err(format!("incompatible sorts for {v}"));
                }
                args.push(Arg::Variable(v));
                continue;
            }
        }
        if !sort.accepts(a) {
            return Err(format!("wrong SPL sort for {functor}"));
        }
        args.push(Arg::Constant(a.clone()));
    }
    Ok(Pattern {
        functor,
        args,
        mode,
        negative,
    })
}

struct Clause<'a> {
    label: Option<&'a str>,
    kind: RuleType,
    body: Vec<Pattern<'a>>,
    head: Pattern<'a>,
    vars: Vars<'a>,
}

pub(super) struct Policy<'a> {
    rules: Vec<Clause<'a>>,
    prefer: Vec<(&'a str, &'a str)>,
    goal: Pattern<'a>,
    slots: Vars<'a>,
}

// One substitution for a constant rule, none for an empty sort. Reserve
// before expanding so a product never overflows or starts an oversized loop.
fn reserve(remaining: &mut usize, widths: &[usize]) -> std::result::Result<usize, Verdict> {
    if widths.contains(&0) {
        return Ok(0);
    }
    let count = widths
        .iter()
        .try_fold(1usize, |n, &width| {
            n.checked_mul(width).filter(|n| *n <= *remaining)
        })
        .ok_or(Verdict::Invalid)?;
    *remaining = remaining.checked_sub(count).ok_or(Verdict::Invalid)?;
    Ok(count)
}

impl<'a> Policy<'a> {
    pub fn parse(language: &str, forms: &'a [SExpr]) -> Result<Self> {
        if language != "spindle" {
            return Err("expected lang spindle".into());
        }
        // An explicit (verify declaration ... literal) and the original
        // declaration ... (query literal) have the same internal policy.
        let (goal, declarations) = match forms {
            [SExpr::List(xs)] if xs.first().is_some_and(|op| op.is_symbol("verify")) => {
                xs[1..].split_last().ok_or("verify needs a final literal")?
            }
            _ => {
                let (last, declarations) = forms.split_last().ok_or("missing query")?;
                (
                    unary(last, "query")
                        .ok_or("expected (verify ... literal) or final (query literal)")?,
                    declarations,
                )
            }
        };
        let mut sig = Signature::new();
        for x in declarations {
            if let ("predicate", args) = form(x)? {
                signature(args, &mut sig)?;
            }
        }
        let mut rules = Vec::new();
        let mut labels = BTreeSet::new();
        let mut prefer = Vec::new();
        for x in declarations {
            let mut vars = Vars::new();
            let (label, kind, body, head) = match form(x)? {
                ("predicate", _) => continue,
                ("prefer", [a, b]) => {
                    prefer.push((name(a)?, name(b)?));
                    continue;
                }
                ("given", [fact]) => (None, RuleType::Fact, vec![], fact),
                (op @ ("always" | "normally" | "except"), [id, body, head]) => {
                    let id = name(id)?;
                    if !labels.insert(id) {
                        return Err(format!("duplicate rule label {id}"));
                    }
                    let terms = match body {
                        SExpr::List(xs) if xs.is_empty() => &[][..],
                        SExpr::List(xs) if xs[0].is_symbol("and") && xs.len() > 1 => &xs[1..],
                        _ => std::slice::from_ref(body),
                    };
                    if terms.len() > 16 {
                        return Err("too many SPL premises".into());
                    }
                    let body = terms
                        .iter()
                        .map(|x| pattern(x, &mut sig, &mut vars))
                        .collect::<Result<_>>()?;
                    let kind = match op {
                        "always" => RuleType::Strict,
                        "normally" => RuleType::Defeasible,
                        _ => RuleType::Defeater,
                    };
                    (Some(id), kind, body, head)
                }
                _ => return Err("unsupported Spindle declaration".into()),
            };
            let bound = vars.len();
            let head = pattern(head, &mut sig, &mut vars)?;
            if vars.len() != bound {
                return Err("SPL head variable has no premise".into());
            }
            rules.push(Clause {
                label,
                kind,
                body,
                head,
                vars,
            });
        }
        // Priority is acyclic. Only declared edges are passed to Spindle.
        let mut pending = prefer.iter().copied().collect::<BTreeSet<_>>();
        if pending.len() != prefer.len()
            || pending
                .iter()
                .any(|(a, b)| !labels.contains(a) || !labels.contains(b))
        {
            return Err("duplicate or undeclared SPL priority".into());
        }
        while !pending.is_empty() {
            let targets = pending.iter().map(|(_, b)| *b).collect::<BTreeSet<_>>();
            let previous = pending.len();
            pending.retain(|(a, _)| targets.contains(a));
            if pending.len() == previous {
                return Err("cyclic SPL priority".into());
            }
        }
        let mut slots = Vars::new();
        let count = sig.len();
        let goal = pattern(goal, &mut sig, &mut slots)?;
        if sig.len() != count {
            return Err("undeclared Spindle goal".into());
        }
        Ok(Self {
            rules,
            prefer,
            goal,
            slots,
        })
    }

    pub fn check(&self, ctx: &CheckContext) -> Result<()> {
        for (&name, &sort) in &self.slots {
            crate::bindings::check(ctx, name, sort)?;
        }
        Ok(())
    }

    pub fn bind(&self, request: &Request) -> Option<BTreeMap<&'a str, Atom>> {
        self.slots
            .iter()
            .map(|(&slot, &sort)| Some((slot, bind(request, slot, sort)?)))
            .collect()
    }

    pub fn instantiate(
        &self,
        bindings: BTreeMap<&'a str, Atom>,
    ) -> std::result::Result<(Theory, Literal), Verdict> {
        let mut ground = Ground::default();
        let goal = ground.literal(&self.goal, &bindings);
        let mut domain: BTreeSet<Atom> = bindings.into_values().collect();
        let mut theory = Theory::new();
        for c in &self.rules {
            for pat in c.body.iter().chain([&c.head]) {
                for arg in &pat.args {
                    if let Arg::Constant(a) = arg {
                        domain.insert(a.clone());
                    }
                }
            }
        }
        // Plan the whole grounding before enumerating a single substitution.
        // Every value was checked on entry. Keep its exact type even in
        // the shared domain of untyped variables.
        let mut domains: BTreeMap<Sort, Vec<&Atom>> = BTreeMap::new();
        for value in &domain {
            domains.entry(Sort::of(value)).or_default().push(value);
            domains.entry(Sort::Any).or_default().push(value);
        }
        let mut remaining = MAX_RULES - theory.rule_count();
        let mut edges = MAX_EDGES;
        let mut counts = BTreeMap::new();
        let mut plan = Vec::new();
        for c in &self.rules {
            let choices: Vec<_> = c
                .vars
                .iter()
                .map(|(&id, sort)| (id, domains.get(sort).map(Vec::as_slice).unwrap_or_default()))
                .collect();
            let widths = choices
                .iter()
                .map(|(_, values)| values.len())
                .collect::<Vec<_>>();
            let size = reserve(&mut remaining, &widths)?;
            if let Some(label) = c.label {
                counts.insert(label, size);
            }
            plan.push((c, choices, size));
        }
        for (a, b) in &self.prefer {
            reserve(&mut edges, &[counts[a], counts[b]])?;
        }
        let mut instances: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for (c, choices, size) in plan {
            for mut k in 0..size {
                let mut substitution = BTreeMap::new();
                for (var, values) in &choices {
                    substitution.insert(*var, values[k % values.len()].clone());
                    k /= values.len();
                }
                let id = format!("r{}", theory.rule_count());
                if let Some(label) = c.label {
                    instances.entry(label).or_default().push(id.clone())
                }
                let head = ground.literal(&c.head, &substitution);
                let body: Vec<Literal> = c
                    .body
                    .iter()
                    .map(|p| ground.literal(p, &substitution))
                    .collect();
                let rule = match c.kind {
                    RuleType::Fact => Rule::fact(id, head),
                    RuleType::Strict => Rule::strict(id, body, head),
                    RuleType::Defeasible => Rule::defeasible(id, body, head),
                    RuleType::Defeater => Rule::defeater(id, body, head),
                };
                theory.add_rule(rule);
            }
        }
        for (a, b) in &self.prefer {
            if let (Some(left), Some(right)) = (instances.get(a), instances.get(b)) {
                for l in left {
                    for r in right {
                        theory.add_superiority(l, r);
                    }
                }
            }
        }
        Ok((theory, goal))
    }
}

#[derive(Default)]
struct Ground<'a>(BTreeMap<(&'a str, Vec<Atom>), usize>);
impl<'a> Ground<'a> {
    fn atom(&mut self, name: &'a str, values: Vec<Atom>) -> Literal {
        let next = self.0.len();
        let id = self.0.entry((name, values)).or_insert(next);
        Literal::simple(format!("a{id}"))
    }
    fn literal(&mut self, pattern: &Pattern<'a>, values: &BTreeMap<&str, Atom>) -> Literal {
        let args = pattern
            .args
            .iter()
            .map(|arg| match arg {
                Arg::Variable(v) => values[v].clone(),
                Arg::Constant(a) => a.clone(),
            })
            .collect();
        let mut l = self.atom(pattern.functor, args);
        l.negation = pattern.negative;
        l.mode = pattern.mode.clone();
        l.deontic_normalized()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expansion_limits_are_inclusive_and_checked_before_enumeration() {
        let mut room = MAX_RULES;
        assert_eq!(reserve(&mut room, &[usize::MAX, 2, 0]), Ok(0));
        assert_eq!(reserve(&mut room, &[2, usize::MAX]), Err(Verdict::Invalid));
        assert_eq!(room, MAX_RULES);
        assert_eq!(reserve(&mut room, &[16, 16]), Ok(MAX_RULES));
        assert_eq!(reserve(&mut room, &[]), Err(Verdict::Invalid));
        assert_eq!(reserve(&mut room, &[0]), Ok(0));
        let mut room = MAX_EDGES;
        assert_eq!(reserve(&mut room, &[32, 65]), Err(Verdict::Invalid));
        assert_eq!(reserve(&mut room, &[32, 64]), Ok(MAX_EDGES));
    }

    #[test]
    #[ignore = "requires lake build in lean-cbcl"]
    fn expansion_plan_matches_lean() {
        let output = std::process::Command::new("lake")
            .args(["env", "lean", "--run", "WitnessScopeOracle.lean"])
            .current_dir(
                std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../lean-cbcl"),
            )
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(
            output.status.success(),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(text.lines().count(), 5000);
        for row in text.lines() {
            let mut fields = row.split_whitespace();
            let [mut room, x, y, z] =
                std::array::from_fn(|_| fields.next().unwrap().parse::<usize>().unwrap());
            let expected = fields.next().unwrap();
            let ok = [&[x, y][..], &[z], &[]]
                .into_iter()
                .all(|widths| reserve(&mut room, widths).is_ok());
            if ok {
                assert_eq!(room.to_string(), expected, "{row}");
            } else {
                assert_eq!(expected, "invalid", "{row}");
            }
        }
    }
}
