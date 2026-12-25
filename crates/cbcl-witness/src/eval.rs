use super::*;
use program::{Connective, Rule, Term};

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
            Some(k) if cbcl_core::keyword::application_field(k) => {
                self.fields.get(k).copied().flatten()?
            }
            Some(_) => return None,
            None => self.payload,
        };
        // Repeated selection inside a quantifier must not amplify an
        // arbitrarily large payload or an unbounded tree of empty lists.
        bounded(core::slice::from_ref(value), 256, MAX_SCALAR_BYTES).then_some(value)
    }
}

type Rows<'a> = BTreeMap<&'a str, BTreeMap<&'a str, &'a SExpr>>;

/// A failed alternative can be outweighed by another branch of `any`.
/// Exhausting the shared scope budget aborts the entire evaluation.
struct Exhausted;

fn exhausted(trace: &mut Trace) -> Exhausted {
    trace.note(Invalid, || Reason::ScopeBudget);
    Exhausted
}

struct Run<'a> {
    ctx: &'a Context<'a>,
    rows: Rows<'a>,
    occupants: Vec<(&'a str, &'a str)>,
    vars: Vec<&'a str>,
    remaining: usize,
    fuel: u64,
}

impl<'a> Context<'a> {
    pub fn evaluate(&'a self, rule: &Rule<'_>, data: &'a SExpr, trace: &mut Trace) -> Verdict {
        let mut run = match self.prepare(data, trace) {
            Ok(run) => run,
            Err(verdict) => return verdict,
        };
        let start = trace.mark();
        let result = run.rule(rule, trace).unwrap_or(Invalid);
        trace.wrap(start, || Frame::Signer(self.signer.into()));
        result
    }

    fn prepare(&'a self, data: &'a SExpr, trace: &mut Trace) -> Result<Run<'a>, Verdict> {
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
            return Err(trace.note(Invalid, || Reason::ScopeBudget));
        }
        let data = if let Some(SExpr::Atom(Atom::Symbol(_))) = list(data)
            .map_err(|_| trace.invalid("malformed witness row"))?
            .first()
        {
            self.objects.resolve(data, trace)?
        } else {
            data
        };
        let mut rows = Rows::new();
        for entry in list(data).map_err(|_| trace.invalid("malformed witness row"))? {
            let (key, fields) = list(entry)
                .map_err(|_| trace.invalid("malformed witness row"))?
                .split_first()
                .ok_or_else(|| trace.invalid("empty witness row"))?;
            let key = sym(key).map_err(|_| trace.invalid("malformed witness row"))?;
            if key != self.signer && !occupants.iter().any(|(_, k)| *k == key) {
                return Err(trace.invalid("witness row is outside the cast"));
            }
            let mut values = BTreeMap::new();
            for pair in fields.chunks(2) {
                let [SExpr::Atom(Atom::Keyword(k)), value] = pair else {
                    return Err(trace.invalid("malformed witness field"));
                };
                if k == cbcl_core::keyword::SIGNER {
                    return Err(trace.invalid(":signer is reserved for authenticated identity"));
                }
                if values.insert(k.as_str(), value).is_some() {
                    return Err(trace.invalid("duplicate witness field"));
                }
            }
            if rows.insert(key, values).is_some() {
                return Err(trace.invalid("duplicate witness row"));
            }
        }
        Ok(Run {
            ctx: self,
            rows,
            occupants,
            vars: vec![self.signer],
            remaining: 65_536,
            fuel: MAX_PASS_FUEL,
        })
    }
}

impl Run<'_> {
    fn spend(&mut self, n: usize, trace: &mut Trace) -> Result<(), Exhausted> {
        self.remaining = self
            .remaining
            .checked_sub(n)
            .ok_or_else(|| exhausted(trace))?;
        Ok(())
    }

    fn term(&self, term: &Term<'_>, trace: &mut Trace) -> Option<SExpr> {
        match term {
            Term::Literal(a) => Some(SExpr::Atom((*a).clone())),
            Term::Content(key) => self.ctx.content.select(*key).cloned().or_else(|| {
                trace.note(Invalid, || Reason::BadContent(key.map(String::from)));
                None
            }),
            Term::Key(i) => Some(symbol(self.vars[*i])),
            Term::Field(i, k) => match self.rows.get(self.vars[*i]).and_then(|row| row.get(k)) {
                Some(value @ SExpr::Atom(_)) if value.byte_size() <= MAX_SCALAR_BYTES => {
                    Some((*value).clone())
                }
                _ => {
                    trace.note(Invalid, || Reason::BadField((*k).into()));
                    None
                }
            },
            Term::Count(role) => Some(SExpr::Atom(Atom::Num(
                self.occupants
                    .iter()
                    .filter(|(r, _)| role.is_none() || Some(*r) == *role)
                    .count() as i64,
            ))),
        }
    }

    fn rule(&mut self, rule: &Rule<'_>, trace: &mut Trace) -> Result<Verdict, Exhausted> {
        let start = trace.mark();
        let result = self.evaluate(rule, trace);
        trace.keep(start, result.as_ref().copied().unwrap_or(Invalid));
        if let Rule::Verify(goal, _) = rule {
            trace.wrap(start, || {
                goal.frame(&goal.language(self.ctx.program), Phase::Verify)
            });
        }
        result
    }

    fn evaluate(&mut self, rule: &Rule<'_>, trace: &mut Trace) -> Result<Verdict, Exhausted> {
        self.spend(1, trace)?;
        Ok(match rule {
            Rule::Combine(op, children) => {
                let mut result = match op {
                    Connective::All => Valid,
                    Connective::Any => Invalid,
                };
                for (index, child) in children.iter().enumerate() {
                    let start = trace.mark();
                    let child = self.rule(child, trace);
                    trace.wrap(start, || match op {
                        Connective::All => Frame::All(index),
                        Connective::Any => Frame::Any(index),
                    });
                    result = match op {
                        Connective::All => result.min(child?),
                        Connective::Any => result.max(child?),
                    };
                }
                result
            }
            Rule::Every(role, _) | Rule::Distinct(role, _) => {
                self.spend(self.occupants.len(), trace)?;
                let mut result = Valid;
                let mut seen = BTreeSet::new();
                for i in 0..self.occupants.len() {
                    let (r, key) = self.occupants[i];
                    if role.is_some() && *role != Some(r) {
                        continue;
                    }
                    self.vars.push(key);
                    let start = trace.mark();
                    let value = match rule {
                        Rule::Every(_, body) => self.rule(body, trace),
                        Rule::Distinct(_, term) => Ok(match self.term(term, trace) {
                            None => Invalid,
                            Some(a) => {
                                if seen.insert(a) {
                                    Valid
                                } else {
                                    trace.note(Invalid, || Reason::NotDistinct)
                                }
                            }
                        }),
                        _ => unreachable!(),
                    };
                    trace.wrap(start, || Frame::Subject {
                        role: r.into(),
                        key: key.into(),
                    });
                    self.vars.pop();
                    result = result.min(value?);
                }
                result
            }
            Rule::Equal(a, b) => match self.term(a, trace).zip(self.term(b, trace)) {
                None => Invalid,
                Some((l, r)) if l == r => Valid,
                Some(_) => trace.note(Invalid, || Reason::NotEqual),
            },
            Rule::Member(term, set) => {
                let mark = trace.mark();
                let result = match self.term(term, trace) {
                    Some(SExpr::Atom(value)) => snapshot::member(
                        self.ctx.program.sets.get(set),
                        &value,
                        self.ctx.objects,
                        trace,
                    ),
                    Some(_) => trace.invalid("membership requires a scalar"),
                    None => Invalid,
                };
                trace.wrap(mark, || Frame::Set((*set).into()));
                result
            }
            Rule::Verify(goal, slots) => {
                let language = goal.language(self.ctx.program);
                self.fuel = self
                    .fuel
                    .checked_sub(language.fuel)
                    .ok_or_else(|| exhausted(trace))?;
                self.spend(256 + slots.len() + language.input_names().len(), trace)?;
                let Some(bindings) = slots
                    .iter()
                    .map(|(name, t)| Some((*name, self.term(t, trace)?)))
                    .collect::<Option<BTreeMap<_, _>>>()
                else {
                    return Ok(Invalid);
                };
                let subject = self.vars.last().expect("sender always bound");
                // Evidence follows the local declaration, never the interpreter.
                let attachment = self
                    .rows
                    .get(subject)
                    .and_then(|row| row.get(goal.name))
                    .copied();
                if language.needs_evidence && attachment.is_none() {
                    return Ok(trace.note(Invalid, || Reason::MissingProof));
                }
                let inputs = match language.resolve(self.ctx, trace) {
                    Ok(inputs) => inputs,
                    Err(verdict) => return Ok(verdict),
                };
                language.execute(
                    self.ctx.profiles,
                    Some(&LanguageCheck {
                        inputs,
                        bindings,
                        subject,
                        signer: self.ctx.signer,
                        statement: self.ctx.challenge,
                        attachment,
                        objects: self.ctx.objects,
                    }),
                    trace,
                )
            }
        })
    }
}
