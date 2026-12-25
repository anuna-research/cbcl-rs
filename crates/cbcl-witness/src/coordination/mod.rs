//! Static coordination for an installed dialect. An admitted cast is a
//! prerequisite of its acts. Evidence, causal fan-in and resource exclusion
//! have different units and are never added together. No guest is executed.
//! See LeanCbcl.Coordination for the exact independent-input model.
use super::{
    language::{Cut, Source},
    program::{Connective, Program, Rule, Set, Term},
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use cbcl_core::{
    canonical::dialect_hash,
    dialect::Dialect,
    protocol::{allowed_single_predecessors, repeat_base_name, NodeRef, StepDecl, BEGIN_KEYWORD},
    role::RoleCardinality,
};
mod state;
mod support;
pub use state::{safe_split, CertificationPlan, Observation, Resource, StatePlan};
pub use support::EvidencePlan;
use support::{Limit, Supports};

/// A source in the positive admission formula. Local checks are free
/// observations. Other inputs are counted once per distinct typed selector.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize),
    serde(tag = "kind", rename_all = "kebab-case")
)]
pub enum Input {
    Check {
        index: usize,
        verifier: Option<String>,
    },
    Root {
        alias: String,
        dialect: String,
    },
    Snapshot {
        pin: String,
    },
    Projection {
        alias: String,
        field: String,
        cut: Selector,
    },
    Presentation {
        verifier: String,
        subject: Subject,
    },
}

impl Input {
    pub fn local(&self) -> bool {
        matches!(self, Self::Check { .. })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize),
    serde(rename_all = "kebab-case")
)]
pub enum Subject {
    Sender,
    Cast,
    Role(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize),
    serde(rename_all = "kebab-case")
)]
pub enum Selector {
    Pin(String),
    Content(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Verifier {
    pub adapter: String,
    pub semantics: String,
    pub fuel: u64,
}

/// Static classification of the evidence gate alone, before resource
/// certification. Unknown preserves useful structural bounds when available.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize),
    serde(rename_all = "kebab-case")
)]
pub enum Requirement {
    Local,
    Evidence,
    Impossible,
    Unknown,
}

/// A missing plan means analysis ran out of work, never a local decision.
/// A present plan is exact for the structural formula. `unknown` records
/// unresolved costs of actual production, cardinality or exclusion.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct ScopePlan {
    pub requirement: Requirement,
    pub evidence: Option<EvidencePlan>,
    pub unknown: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Direct {
    /// Type-level patterns. An empty row needs no prior act type.
    pub alternatives: Vec<Vec<String>>,
    pub minimum_types: Option<usize>,
    /// A multiple citation additionally needs each sealed sender for
    /// the given type. The cast determines how many messages this takes.
    pub indexed_senders: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Operation {
    pub predecessors: BTreeMap<String, Direct>,
    pub witness: ScopePlan,
    pub resources: Vec<Resource>,
    pub freezes: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Report {
    pub dialect: String,
    pub pin: String,
    pub cast: Option<ScopePlan>,
    pub acts: BTreeMap<String, Operation>,
    pub verifiers: BTreeMap<String, Verifier>,
    pub state: StatePlan,
}

struct Compiler<'a> {
    program: &'a Program<'a>,
    inputs: BTreeMap<Input, usize>,
    checks: Vec<(&'a Rule<'a>, Vec<Subject>)>,
    bindings: Vec<Subject>,
    work: usize,
    unknown: BTreeSet<String>,
    verifiers: &'a mut BTreeMap<String, Verifier>,
}

impl<'a> Compiler<'a> {
    fn input(&mut self, item: Input) -> Supports {
        let next = self.inputs.len();
        Supports::atom(*self.inputs.entry(item).or_insert(next))
    }

    // Repeated tests are the same decision variable within a binding
    // environment. In particular A or (A and B) never needs B.
    fn check(&mut self, rule: &'a Rule<'a>, verifier: Option<&str>) -> Supports {
        let index = self
            .checks
            .iter()
            .position(|(prior, bindings)| *prior == rule && *bindings == self.bindings)
            .unwrap_or_else(|| {
                self.checks.push((rule, self.bindings.clone()));
                self.checks.len() - 1
            });
        self.input(Input::Check {
            index: index + 1,
            verifier: verifier.map(String::from),
        })
    }

    fn rule(&mut self, rule: &'a Rule<'a>) -> Result<Supports, Limit> {
        match rule {
            Rule::Combine(op, children) => {
                let mut result = Supports::constant(*op == Connective::All);
                for child in children {
                    let next = self.rule(child)?;
                    result = result.merge(next, *op, &mut self.work)?;
                }
                Ok(result)
            }
            Rule::Every(role, body) => {
                let group = role.map_or(Subject::Cast, |r| Subject::Role(r.into()));
                self.unknown.insert(format!(
                    "per-subject obligations depend on the sealed {group:?}"
                ));
                self.bindings.push(group);
                let result = self.rule(body);
                self.bindings.pop();
                result
            }
            Rule::Equal(Term::Literal(a), Term::Literal(b)) => Ok(Supports::constant(a == b)),
            Rule::Distinct(..) | Rule::Equal(..) => Ok(self.check(rule, None)),
            Rule::Member(value, name) => match &self.program.sets[name] {
                Set::Literal(members) => match value {
                    Term::Literal(v) => Ok(Supports::constant(members.contains(v))),
                    _ if members.is_empty() => Ok(Supports::constant(false)),
                    _ => Ok(self.check(rule, None)),
                },
                Set::Snapshot(pin) => {
                    let input = self.input(Input::Snapshot { pin: (*pin).into() });
                    self.check(rule, None)
                        .merge(input, Connective::All, &mut self.work)
                }
            },
            Rule::Verify(goal, _) => {
                let lang = goal.language(self.program);
                self.verifiers
                    .entry(goal.name.into())
                    .or_insert_with(|| Verifier {
                        adapter: lang.name.into(),
                        semantics: lang.semantics.into(),
                        fuel: lang.fuel,
                    });
                let mut result = self.check(rule, Some(goal.name));
                if lang.needs_evidence {
                    let proof = self.input(Input::Presentation {
                        verifier: goal.name.into(),
                        subject: self.bindings.last().cloned().unwrap_or(Subject::Sender),
                    });
                    result = result.merge(proof, Connective::All, &mut self.work)?;
                }
                for source in lang.sources.values() {
                    let input = match source {
                        Source::Set(name) => match self.program.sets[name] {
                            Set::Literal(_) => continue,
                            Set::Snapshot(pin) => Input::Snapshot { pin: pin.into() },
                        },
                        Source::Thread { alias, field, cut } => Input::Projection {
                            alias: (*alias).into(),
                            field: (*field).into(),
                            cut: match cut {
                                Cut::Pinned(p) => Selector::Pin((*p).into()),
                                Cut::Content(k) => Selector::Content((*k).into()),
                            },
                        },
                    };
                    result = result.merge(self.input(input), Connective::All, &mut self.work)?;
                }
                Ok(result)
            }
        }
    }

    fn scope(mut self, d: &Dialect, target: Option<&'a str>) -> ScopePlan {
        let result = (|| -> Result<Supports, Limit> {
            let mut gate = match self.program.rules.get(&target) {
                None => Supports::constant(true),
                Some(rule) => self.rule(rule)?,
            };
            if target.is_none() {
                for t in &d.threads {
                    let root = self.input(Input::Root {
                        alias: t.name.clone(),
                        dialect: t.dialect.as_str().into(),
                    });
                    gate = gate.merge(root, Connective::All, &mut self.work)?;
                }
            }
            Ok(gate)
        })();
        let evidence = match result {
            Ok(rows) => {
                let plan = EvidencePlan::build(self.inputs, rows);
                for input in &plan.atoms {
                    if let Input::Check {
                        verifier: Some(name),
                        ..
                    } = input
                    {
                        self.unknown
                            .insert(format!("{name} is opaque beyond its declared inputs"));
                    }
                }
                Some(plan)
            }
            Err(_) => {
                self.unknown
                    .insert("support expansion limit exceeded".into());
                None
            }
        };
        let requirement = match &evidence {
            None => Requirement::Unknown,
            Some(_) if !self.unknown.is_empty() => Requirement::Unknown,
            Some(p) if p.minimum_success.is_none() => Requirement::Impossible,
            Some(p) if p.decision.is_empty() => Requirement::Local,
            Some(_) => Requirement::Evidence,
        };
        ScopePlan {
            requirement,
            evidence,
            unknown: self.unknown,
        }
    }
}

fn predecessors(d: &Dialect, step: &StepDecl) -> Direct {
    let mut rows = BTreeSet::new();
    if step.predecessors.is_empty() {
        rows.insert(vec![]);
    }
    for verb in allowed_single_predecessors(step) {
        rows.insert(if verb == BEGIN_KEYWORD {
            vec![]
        } else {
            vec![verb]
        });
    }
    // verify_causal and repeat::Resolution accept only the first All for
    // type coverage. Projection's occupant check scans every All (REQ-618).
    let mut indexed_senders = BTreeMap::new();
    let mut first = true;
    for node in &step.predecessors {
        let NodeRef::All(verbs) = node else { continue };
        if first {
            rows.insert(verbs.iter().cloned().collect());
            first = false;
        }
        for verb in verbs {
            if let Some(role) = d
                .find_performative(repeat_base_name(verb))
                .and_then(|p| p.role.as_ref())
            {
                if d.roles
                    .iter()
                    .any(|r| r.name == role.from && r.cardinality == RoleCardinality::Indexed)
                {
                    indexed_senders.insert(verb.clone(), role.from.clone());
                }
            }
        }
    }
    Direct {
        minimum_types: rows.iter().map(Vec::len).min(),
        alternatives: rows.into_iter().collect(),
        indexed_senders,
    }
}

/// Analyse a verified, installed dialect. The optional roster has the same
/// trust boundary and validation rules as the quorum runtime's instance roster.
pub fn analyse(d: &Dialect, validators: Option<&[String]>) -> Result<Report, String> {
    let pin = dialect_hash(d);
    if d.hash.as_ref() != Some(&pin) {
        return Err("coordination analysis requires the installed dialect hash".into());
    }
    let program = Program::parse(d)?;
    let mut verifiers = BTreeMap::new();
    let mut scope = |target: Option<&str>| {
        Compiler {
            program: &program,
            inputs: BTreeMap::new(),
            checks: Vec::new(),
            bindings: Vec::new(),
            work: 500_000,
            unknown: BTreeSet::new(),
            verifiers: &mut verifiers,
        }
        .scope(d, target)
    };
    let cast = (!d.roles.is_empty()).then(|| scope(None));
    let mut patterns = BTreeMap::<&str, BTreeMap<String, Direct>>::new();
    for verb in &d.performatives {
        patterns.entry(&verb.name).or_default();
    }
    if let Some(protocol) = &d.causal_protocol {
        for (step, decl) in protocol
            .steps
            .iter()
            .filter(|(k, _)| k.as_str() != BEGIN_KEYWORD)
        {
            patterns
                .entry(repeat_base_name(step))
                .or_default()
                .insert(step.clone(), predecessors(d, decl));
        }
    }
    let mut acts = BTreeMap::new();
    for (name, predecessors) in patterns {
        acts.insert(
            name.to_string(),
            Operation {
                predecessors,
                witness: scope(Some(name)),
                resources: Vec::new(),
                freezes: Vec::new(),
            },
        );
    }
    let state = state::analyse(d, &mut acts, validators)?;
    Ok(Report {
        dialect: d.name.clone(),
        pin,
        cast,
        acts,
        verifiers,
        state,
    })
}
