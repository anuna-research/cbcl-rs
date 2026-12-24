use super::*;
use program::{Rule, Term};

pub(super) struct Context<'a> {
    pub content: Content<'a>,
    pub cast: &'a Cast,
    pub objects: &'a Evidence,
    pub profiles: &'a dyn Profiles,
    pub program: &'a Program<'a>,
    pub signer: &'a str,
    pub challenge: &'a str,
}

/// The first positional value and named application arguments of the
/// authenticated act. Never look inside its evidence or expand templates.
pub(super) struct Content<'a> {
    payload: &'a SExpr,
    fields: BTreeMap<&'a str, Option<&'a SExpr>>,
}

impl<'a> Content<'a> {
    pub fn from_simple(simple: &'a Message) -> Self {
        let Message::Simple {
            content, params, ..
        } = simple
        else {
            unreachable!("split_act returns a simple message")
        };
        let mut fields = BTreeMap::new();
        let mut iter = params.iter();
        while let Some(x) = iter.next() {
            if let SExpr::Atom(Atom::Keyword(k)) = x {
                // The wire parser rejects duplicates. Programmatically built
                // messages must not acquire first- or last-wins semantics.
                let value = iter.next();
                fields
                    .entry(k.as_str())
                    .and_modify(|v| *v = None)
                    .or_insert(value);
            }
        }
        Self {
            payload: content,
            fields,
        }
    }

    pub(super) fn select(&self, key: Option<&str>) -> Option<&SExpr> {
        let value = match key {
            Some(k) => self.fields.get(k).copied().flatten()?,
            None => self.payload,
        };
        // Repeated selection inside a quantifier must not amplify an
        // arbitrarily large payload or an unbounded tree of empty lists.
        bounded(core::slice::from_ref(value), 256, MAX_SCALAR_BYTES).then_some(value)
    }
}

type Rows<'a> = BTreeMap<&'a str, BTreeMap<&'a str, &'a SExpr>>;

struct Run<'a> {
    ctx: &'a Context<'a>,
    rows: Rows<'a>,
    occupants: Vec<(&'a str, &'a str)>,
    vars: Vec<&'a str>,
    remaining: usize,
    fuel: u64,
}

impl<'a> Context<'a> {
    pub fn evaluate(&'a self, rule: &Rule<'_>, data: &'a SExpr) -> Result<Verdict, Verdict> {
        let mut occupants = Vec::new();
        for (role, key) in &self.cast.singleton {
            occupants.push((role.as_str(), key.0.as_str()));
        }
        for (role, keys) in &self.cast.indexed {
            for key in keys {
                occupants.push((role.as_str(), key.0.as_str()));
            }
        }
        if occupants.len() > 256
            || self.signer.len() > MAX_SCALAR_BYTES
            || occupants
                .iter()
                .any(|(_, key)| key.len() > MAX_SCALAR_BYTES)
        {
            return Err(Invalid);
        }
        let data =
            if let Some(SExpr::Atom(Atom::Symbol(_))) = list(data).map_err(|_| Invalid)?.first() {
                self.objects.resolve(data)?
            } else {
                data
            };
        let mut rows = Rows::new();
        for entry in list(data).map_err(|_| Invalid)? {
            let (key, fields) = list(entry)
                .map_err(|_| Invalid)?
                .split_first()
                .ok_or(Invalid)?;
            let key = sym(key).map_err(|_| Invalid)?;
            if key != self.signer && !occupants.iter().any(|(_, k)| *k == key) {
                return Err(Invalid);
            }
            let mut values = BTreeMap::new();
            for pair in fields.chunks(2) {
                let [SExpr::Atom(Atom::Keyword(k)), value] = pair else {
                    return Err(Invalid);
                };
                if values.insert(k.as_str(), value).is_some() {
                    return Err(Invalid);
                }
            }
            if rows.insert(key, values).is_some() {
                return Err(Invalid);
            }
        }
        let mut run = Run {
            ctx: self,
            rows,
            occupants,
            vars: vec![self.signer],
            remaining: 65536,
            fuel: MAX_PASS_FUEL,
        };
        run.rule(rule)
    }
}

impl Run<'_> {
    fn spend(&mut self, n: usize) -> Result<(), Verdict> {
        self.remaining = self.remaining.checked_sub(n).ok_or(Invalid)?;
        Ok(())
    }

    fn term(&self, term: &Term<'_>) -> Option<SExpr> {
        match term {
            Term::Literal(a) => Some(SExpr::Atom((*a).clone())),
            Term::Content(key) => self.ctx.content.select(*key).cloned(),
            Term::Key(i) => Some(symbol(self.vars[*i])),
            Term::Field(i, k) => match self.rows.get(self.vars[*i])?.get(k)? {
                value @ SExpr::Atom(_) if value.byte_size() <= MAX_SCALAR_BYTES => {
                    Some((*value).clone())
                }
                _ => None,
            },
            Term::Count(role) => Some(SExpr::Atom(Atom::Num(
                self.occupants
                    .iter()
                    .filter(|(r, _)| role.is_none() || Some(*r) == *role)
                    .count() as i64,
            ))),
        }
    }

    fn rule(&mut self, rule: &Rule<'_>) -> Result<Verdict, Verdict> {
        self.spend(1)?;
        Ok(match rule {
            Rule::Combine(all, children) => {
                let mut result = if *all { Valid } else { Invalid };
                for child in children {
                    let v = self.rule(child)?;
                    result = if *all { result.min(v) } else { result.max(v) };
                }
                result
            }
            Rule::Every(role, _) | Rule::Distinct(role, _) => {
                self.spend(self.occupants.len())?;
                let mut result = Valid;
                let mut seen = BTreeSet::new();
                for i in 0..self.occupants.len() {
                    let (r, key) = self.occupants[i];
                    if role.is_some() && *role != Some(r) {
                        continue;
                    }
                    self.vars.push(key);
                    let value = match rule {
                        Rule::Every(_, body) => self.rule(body)?,
                        Rule::Distinct(_, term) => {
                            Verdict::check(self.term(term).is_some_and(|a| seen.insert(a)))
                        }
                        _ => unreachable!(),
                    };
                    self.vars.pop();
                    result = result.min(value);
                }
                result
            }
            Rule::Equal(a, b) => {
                Verdict::check(self.term(a).zip(self.term(b)).is_some_and(|(l, r)| l == r))
            }
            Rule::Member(term, set) => match self.term(term) {
                Some(SExpr::Atom(value)) => {
                    snapshot::member(self.ctx.program.sets.get(set), &value, self.ctx.objects)
                }
                _ => Invalid,
            },
            Rule::Language(goal, slots) => {
                let language = goal.language(self.ctx.program);
                self.fuel = self.fuel.checked_sub(language.fuel).ok_or(Invalid)?;
                self.spend(256 + slots.len() + language.input_names().len())?;
                let Some(bindings) = slots
                    .iter()
                    .map(|(name, t)| Some((*name, self.term(t)?)))
                    .collect::<Option<BTreeMap<_, _>>>()
                else {
                    return Ok(Invalid);
                };
                // Missing or invalid inputs affect only this leaf. A sibling
                // of an `any` may still independently satisfy the witness.
                let inputs = match language.resolve(self.ctx) {
                    Ok(inputs) => inputs,
                    Err(verdict) => return Ok(verdict),
                };
                let subject = self.vars.last().expect("sender always bound");
                language.execute(
                    self.ctx.profiles,
                    Some(&LanguageCheck {
                        inputs,
                        bindings,
                        subject,
                        statement: self.ctx.challenge,
                        attachment: self
                            .rows
                            .get(subject)
                            .and_then(|row| row.get(language.name))
                            .copied(),
                        objects: self.ctx.objects,
                    }),
                )
            }
            Rule::Verify(predicate, args) => {
                self.spend(64 + args.len())?;
                let Some(arguments) = args
                    .iter()
                    .map(|t| self.term(t))
                    .collect::<Option<Vec<_>>>()
                else {
                    return Ok(Invalid);
                };
                let subject = self.vars.last().expect("sender always bound");
                let Some(data) = self
                    .rows
                    .get(subject)
                    .and_then(|row| row.get(predicate.name).or_else(|| row.get("evidence")))
                else {
                    return Ok(Invalid);
                };
                let evidence = match self.ctx.objects.resolve(data) {
                    Ok(e) => e,
                    Err(v) => return Ok(v),
                };
                self.ctx.profiles.verify(&Check {
                    profile: predicate.profile,
                    options: predicate.options,
                    predicate: predicate.name,
                    parameters: predicate.parameters,
                    arguments: &arguments,
                    subject,
                    statement: self.ctx.challenge,
                    threads: crate::threads::BoundThreads::new(self.ctx.cast, self.ctx.objects),
                    evidence,
                    sets: &self.ctx.program.sets,
                    objects: self.ctx.objects,
                })
            }
        })
    }
}
