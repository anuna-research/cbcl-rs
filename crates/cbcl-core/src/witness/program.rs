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
    pub languages: BTreeMap<&'a str, Block<'a>>,
    predicates: BTreeMap<&'a str, Predicate<'a>>,
    pub rules: BTreeMap<Option<&'a str>, Rule<'a>>,
}

pub(super) enum Term<'a> {
    Literal(&'a Atom),
    Content(Option<&'a str>),
    Key(usize),
    Field(usize, &'a str),
    Count(Option<&'a str>),
}

pub(super) enum Rule<'a> {
    Combine(bool, Vec<Self>),
    Every(Option<&'a str>, Box<Self>),
    Distinct(Option<&'a str>, Term<'a>),
    Equal(Term<'a>, Term<'a>),
    Member(Term<'a>, &'a str),
    Verify(Predicate<'a>, Vec<Term<'a>>),
    Language(Goal<'a>, BTreeMap<&'a str, Term<'a>>),
}

#[derive(Clone, Copy)]
pub(super) struct Predicate<'a> {
    pub name: &'a str,
    pub parameters: &'a [SExpr],
    pub profile: &'a str,
    pub options: &'a [SExpr],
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
        let mut languages = BTreeMap::new();
        for declaration in &d.witnesses {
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
                ("lang", [name, declarations @ ..]) => {
                    let name = sym(name)?;
                    if languages.insert(name, declarations).is_some() {
                        return Err(format!("duplicate witness language {name}"));
                    }
                }
                ("predicate", [name, params, body]) => {
                    let name = sym(name)?;
                    let parameters = list(params)?;
                    if parameters.len() > 32 {
                        return Err("resource-limit: witness predicate arity".into());
                    }
                    let mut names = BTreeSet::new();
                    for p in parameters {
                        if !names.insert(sym(p)?) {
                            return Err("duplicate predicate parameter".into());
                        }
                    }
                    let (profile, options) = form(body)?;
                    let pred = Predicate {
                        name,
                        parameters,
                        profile,
                        options,
                    };
                    if program.predicates.insert(name, pred).is_some() {
                        return Err(format!("duplicate predicate {name}"));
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
        for (name, declarations) in languages {
            let block = Block::parse(declarations, d, &program.sets)?;
            program.languages.insert(name, block);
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
            ("lang", [name, goal]) => {
                let name = sym(name)?;
                let block = self
                    .languages
                    .get(name)
                    .ok_or_else(|| format!("undeclared witness language {name}"))?;
                block.check_scope(scope)?;
                let mut slots = BTreeMap::new();
                collect_inputs(goal, scope, bindings.len() - 1, &mut slots)?;
                Ok(Rule::Language(Goal { name, goal, scope }, slots))
            }
            ("verify", [name, args @ ..]) => {
                let name = sym(name)?;
                let p = self
                    .predicates
                    .get(name)
                    .ok_or_else(|| format!("unknown predicate {name}"))?;
                if p.parameters.len() != args.len() {
                    return Err(format!("wrong arity for {name}"));
                }
                Ok(Rule::Verify(
                    *p,
                    args.iter()
                        .map(|x| term(d, x, scope, bindings))
                        .collect::<Result<_>>()?,
                ))
            }
            _ => Err("invalid witness expression".into()),
        }
    }
}

impl Program<'_> {
    pub(super) fn validate_languages(&self, profiles: &dyn Profiles) -> Result<Verdict> {
        let mut fuel = MAX_PASS_FUEL;
        let mut result = Valid;
        for rule in self.rules.values() {
            rule.validate_languages(profiles, self, &mut fuel, &mut result)?;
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
    ) -> Result<()> {
        match self {
            Self::Combine(_, rules) => rules
                .iter()
                .try_for_each(|r| r.validate_languages(profiles, program, fuel, result)),
            Self::Every(_, rule) => rule.validate_languages(profiles, program, fuel, result),
            Self::Language(goal, _) => {
                let language = goal.language(program);
                *fuel = fuel
                    .checked_sub(language.fuel)
                    .ok_or("language validation budget exhausted")?;
                match language.execute(profiles, None) {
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
