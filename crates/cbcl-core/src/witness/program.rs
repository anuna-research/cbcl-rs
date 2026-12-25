//! Recognise the complete, bounded language before evaluating any branch.
use super::*;
use crate::shape::ShapeRule;
use alloc::{boxed::Box, format};
use language::{Block, Goal};

type Result<T> = core::result::Result<T, String>;

pub(super) fn sym(x: &SExpr) -> Result<&str> {
    match x {
        SExpr::Atom(Atom::Symbol(s)) => Ok(s),
        _ => Err("expected a symbol".into()),
    }
}

pub(super) fn list(x: &SExpr) -> Result<&[SExpr]> {
    match x {
        SExpr::List(xs) => Ok(xs),
        _ => Err("expected a list".into()),
    }
}

pub(super) fn form(x: &SExpr) -> Result<(&str, &[SExpr])> {
    let (head, tail) = list(x)?.split_first().ok_or("empty witness form")?;
    Ok((sym(head)?, tail))
}

pub(super) enum Set<'a> {
    Literal(BTreeSet<&'a Atom>),
    Snapshot(&'a str),
}

#[derive(Default)]
pub(super) struct Program<'a> {
    pub sets: BTreeMap<&'a str, Set<'a>>,
    pub verifiers: BTreeMap<&'a str, Block<'a>>,
    pub rules: BTreeMap<Option<&'a str>, Rule<'a>>,
}

#[derive(PartialEq, Eq)]
pub(super) enum Term<'a> {
    Literal(&'a Atom),
    Content(Option<&'a str>),
    Key(usize),
    Field(usize, &'a str),
    Count(Option<&'a str>),
}

#[derive(PartialEq, Eq)]
pub(super) enum Rule<'a> {
    Combine(bool, Vec<Self>),
    Every(Option<&'a str>, Box<Self>),
    Distinct(Option<&'a str>, Term<'a>),
    Equal(Term<'a>, Term<'a>),
    Member(Term<'a>, &'a str),
    Verify(Goal<'a>, BTreeMap<&'a str, Term<'a>>),
}

// Do not recurse over untrusted programmatically constructed trees before
// bounding them. The text parser has its own, independent size limits.
pub(super) fn bounded(xs: &[SExpr], mut nodes: usize, mut bytes: usize) -> bool {
    let mut stack = vec![(xs, 0)];
    while let Some((xs, depth)) = stack.pop() {
        if depth > 32 || xs.len() > nodes {
            return false;
        }
        nodes -= xs.len();
        for x in xs {
            match x {
                SExpr::List(children) => stack.push((children, depth + 1)),
                _ if x.byte_size() > bytes => return false,
                _ => bytes -= x.byte_size(),
            }
        }
    }
    true
}

impl<'a> Program<'a> {
    pub fn parse(d: &'a Dialect) -> Result<Self> {
        crate::threads::validate(d)?;
        if !bounded(&d.witnesses, 2048, 131072) {
            return Err("resource-limit: witness declaration size".into());
        }
        if (!d.witnesses.is_empty() || !d.threads.is_empty())
            && d.shapes.iter().any(|shape| {
                shape.rules.iter().any(|rule| {
                    matches!(rule,
                    ShapeRule::Require{ keyword, .. } | ShapeRule::Optional{ keyword, .. }
                        if keyword == "witness")
                })
            })
        {
            return Err(":witness is reserved for evidence in a witness dialect".into());
        }
        let mut program = Self::default();
        let mut scopes = BTreeMap::new();
        let mut verifiers = BTreeMap::new();
        for declaration in &d.witnesses {
            if matches!(form(declaration), Ok(("lang", _))) {
                return Err("name the language block with (theory name (lang ...)) and use (verify name goal)".into());
            }
            if !syntax::declaration(declaration) {
                return Err("invalid witness declaration syntax".into());
            }
            match form(declaration)? {
                ("set", [name, values @ ..]) => {
                    let name = sym(name)?;
                    let set = if let [SExpr::List(xs)] = values {
                        match xs.as_slice() {
                            [head, SExpr::Atom(Atom::Str(pin))]
                                if head.is_symbol("snapshot")
                                    && crate::multihash::decode(pin).is_some() =>
                            {
                                Set::Snapshot(pin)
                            }
                            _ => return Err("expected (snapshot \"f1220…\")".into()),
                        }
                    } else {
                        let mut set = BTreeSet::new();
                        for x in values {
                            let SExpr::Atom(a) = x else {
                                return Err("expected scalar set member".into());
                            };
                            if !set.insert(a) {
                                return Err("duplicate set member".into());
                            }
                        }
                        Set::Literal(set)
                    };
                    if program.sets.insert(name, set).is_some() {
                        return Err(format!("duplicate set {name}"));
                    }
                }
                (kind @ ("theory" | "predicate"), [name, rest @ ..]) => {
                    let name = language::name(name)?;
                    let (params, body) = match (kind, rest) {
                        ("theory", [body]) => (None, body),
                        ("predicate", [params, body]) => (Some(params), body),
                        _ => return Err("expected a named theory or predicate".into()),
                    };
                    if verifiers.insert(name, (params, body)).is_some() {
                        return Err(format!("duplicate verifier {name}"));
                    }
                }
                ("witness", [target, expression]) => {
                    let scope = if target.is_symbol("cast") && !d.roles.is_empty() {
                        None
                    } else if let Ok(("act", [verb])) = form(target) {
                        let verb = sym(verb)?;
                        if !d.defines_performative(verb) {
                            return Err(format!("unknown witness act {verb}"));
                        }
                        Some(verb)
                    } else {
                        return Err("witness requires a declared cast or (act name)".into());
                    };
                    if scopes.insert(scope, expression).is_some() {
                        return Err("duplicate witness scope".into());
                    }
                }
                _ => return Err("invalid witness declaration".into()),
            }
        }
        if !d.witnesses.is_empty() && scopes.is_empty() {
            return Err("witness declarations require an obligation".into());
        }
        // Set references can point forward. Check every shared binding,
        // including those in an unselected or unsupported language.
        for (name, (params, body)) in verifiers {
            let block = Block::parse(params, body, d, &program.sets)?;
            program.verifiers.insert(name, block);
        }
        for (scope, expr) in scopes {
            let target = if scope.is_some() {
                Scope::Act
            } else {
                Scope::Cast
            };
            let rule = program.rule(d, expr, target, &mut vec!["sender"])?;
            program.rules.insert(scope, rule);
        }
        Ok(program)
    }

    fn rule(
        &self,
        d: &'a Dialect,
        x: &'a SExpr,
        scope: Scope,
        bindings: &mut Vec<&'a str>,
    ) -> Result<Rule<'a>> {
        match form(x)? {
            (op @ ("all" | "any"), xs) if xs.len() >= 2 => Ok(Rule::Combine(
                op == "all",
                xs.iter()
                    .map(|x| self.rule(d, x, scope, bindings))
                    .collect::<Result<_>>()?,
            )),
            (op @ ("every" | "distinct"), [var, domain, body]) => {
                let var = sym(var)?;
                if bindings.contains(&var) {
                    return Err("witness variable shadows another binding".into());
                }
                let role = collection(d, domain)?;
                bindings.push(var);
                let result = if op == "every" {
                    Rule::Every(role, Box::new(self.rule(d, body, scope, bindings)?))
                } else {
                    Rule::Distinct(role, term(d, body, scope, bindings)?)
                };
                bindings.pop();
                Ok(result)
            }
            ("=", [l, r]) => Ok(Rule::Equal(
                term(d, l, scope, bindings)?,
                term(d, r, scope, bindings)?,
            )),
            ("member", [x, set]) => {
                let set = sym(set)?;
                if !self.sets.contains_key(set) {
                    return Err(format!("unknown set {set}"));
                }
                Ok(Rule::Member(term(d, x, scope, bindings)?, set))
            }
            ("verify", [name, args @ ..]) => {
                let name = sym(name)?;
                let block = self
                    .verifiers
                    .get(name)
                    .ok_or_else(|| format!("undeclared verifier {name}"))?;
                block.check_scope(scope)?;
                let mut slots = BTreeMap::new();
                let goal = if let Some(params) = block.parameters {
                    let names = list(params)?;
                    if args.len() != names.len() {
                        return Err(format!("wrong arity for {name}"));
                    }
                    for (formal, actual) in names.iter().zip(args) {
                        slots.insert(sym(formal)?, term(d, actual, scope, bindings)?);
                    }
                    params
                } else {
                    let [goal] = args else {
                        return Err(format!("expected one proposition for theory {name}"));
                    };
                    form(goal)?;
                    collect_inputs(goal, scope, bindings.len() - 1, &mut slots)?;
                    goal
                };
                Ok(Rule::Verify(Goal { name, goal, scope }, slots))
            }
            _ => Err("invalid witness expression".into()),
        }
    }
}

impl Program<'_> {
    pub(super) fn validate_languages(
        &self,
        profiles: &dyn Profiles,
        trace: &mut Trace,
    ) -> Result<Verdict> {
        let mut fuel = MAX_PASS_FUEL;
        let mut result = Valid;
        for (key, rule) in &self.rules {
            let mark = trace.mark();
            let check = rule.validate_languages(profiles, self, &mut fuel, &mut result, trace);
            trace.wrap(mark, || match key {
                Some(name) => Frame::Act((*name).into()),
                None => Frame::Cast,
            });
            check?;
        }
        Ok(result)
    }
}

impl Rule<'_> {
    fn validate_languages(
        &self,
        profiles: &dyn Profiles,
        program: &Program<'_>,
        fuel: &mut u64,
        result: &mut Verdict,
        trace: &mut Trace,
    ) -> Result<()> {
        match self {
            Self::Combine(_, rules) => rules
                .iter()
                .try_for_each(|r| r.validate_languages(profiles, program, fuel, result, trace)),
            Self::Every(_, rule) => rule.validate_languages(profiles, program, fuel, result, trace),
            Self::Verify(goal, _) => {
                let language = goal.language(program);
                let mark = trace.mark();
                let outcome = match fuel.checked_sub(language.fuel) {
                    Some(left) => {
                        *fuel = left;
                        language.execute(profiles, None, trace)
                    }
                    None => {
                        trace.note(Invalid, || Reason::ScopeBudget);
                        trace.wrap(mark, || goal.frame(&language, Phase::Validate));
                        return Err("language validation budget exhausted".into());
                    }
                };
                trace.wrap(mark, || goal.frame(&language, Phase::Validate));
                match outcome {
                    Invalid => {
                        return Err(format!(
                            "invalid or over-budget {} language declaration",
                            language.name
                        ))
                    }
                    Unknown => *result = Unknown,
                    Valid => (),
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

pub(super) fn application_field(key: &str) -> bool {
    !key.is_empty() && key != "witness" && !crate::state::ROUTING_KEYWORDS.contains(&key)
}

// Only the judgement has CBCL input slots. Variables inside a signed theory
// belong to its own language. A value replacing a slot is never evaluated.
fn collect_inputs<'a>(
    expr: &'a SExpr,
    scope: Scope,
    subject: usize,
    inputs: &mut BTreeMap<&'a str, Term<'a>>,
) -> Result<()> {
    match expr {
        SExpr::List(xs) => {
            for x in xs {
                collect_inputs(x, scope, subject, inputs)?;
            }
        }
        SExpr::Atom(Atom::Symbol(s)) if s.starts_with('?') => {
            let key = &s[1..];
            let t = match key {
                "sender" => Term::Key(0),
                "subject" => Term::Key(subject),
                "" => return Err(format!("invalid witness slot {s}")),
                _ if scope != Scope::Act || !application_field(key) => {
                    return Err(format!("{s} is not an application field in this scope"))
                }
                _ => Term::Content(Some(key)),
            };
            inputs.insert(s, t);
            if inputs.len() > 32 {
                return Err("resource-limit: too many language slots".into());
            }
        }
        _ => {}
    }
    Ok(())
}

fn collection<'a>(d: &Dialect, x: &'a SExpr) -> Result<Option<&'a str>> {
    if x.is_symbol("cast") && !d.roles.is_empty() {
        return Ok(None);
    }
    if let Ok(("role", [role])) = form(x) {
        let role = sym(role)?;
        if d.roles.iter().any(|r| r.name == role) {
            return Ok(Some(role));
        }
    }
    Err("unknown witness collection".into())
}

fn term<'a>(d: &Dialect, x: &'a SExpr, scope: Scope, vars: &[&str]) -> Result<Term<'a>> {
    let var = |x| {
        let name = sym(x)?;
        vars.iter()
            .position(|v| *v == name)
            .ok_or_else(|| format!("unbound witness variable {name}"))
    };
    if x.is_symbol("sender") {
        return Ok(Term::Key(0));
    }
    if let SExpr::Atom(a) = x {
        if x.byte_size() > MAX_SCALAR_BYTES {
            return Err("resource-limit: witness scalar size".into());
        }
        return Ok(Term::Literal(a));
    }
    match form(x)? {
        ("content", _) if scope != Scope::Act => Err("content requires an act witness".into()),
        ("content", []) => Ok(Term::Content(None)),
        ("content", [SExpr::Atom(Atom::Keyword(k))]) => {
            if !application_field(k) {
                return Err(format!(":{k} is not an application field"));
            }
            Ok(Term::Content(Some(k)))
        }
        ("key", [p]) => Ok(Term::Key(var(p)?)),
        ("field", [p, SExpr::Atom(Atom::Keyword(k))]) if k != "evidence" => {
            Ok(Term::Field(var(p)?, k))
        }
        ("count", [domain]) => Ok(Term::Count(collection(d, domain)?)),
        _ => Err("invalid witness value".into()),
    }
}
