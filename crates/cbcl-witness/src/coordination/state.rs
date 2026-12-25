//! State observations do not introduce admission rules. For example a
//! threshold on a vote count is a read, not a quorum on each vote.
use super::{BTreeMap, Dialect, Operation, String, Vec};
use alloc::format;
use cbcl_core::{
    certification::Certification,
    escrow::{CounterRule, Ownership},
    protocol::repeat_base_name,
    serializer::serialize,
    state::{Entry, Rule},
};

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize),
    serde(tag = "kind", rename_all = "kebab-case")
)]
pub enum CertificationPlan {
    HostGate,
    Quorum {
        validators: u64,
        faults: u32,
        signatures: u64,
        needs_roster: bool,
    },
    InstanceRoster,
}

impl CertificationPlan {
    fn resolve(rule: &Certification, roster: Option<&[String]>) -> Result<Self, String> {
        match rule {
            Certification::HostGate => Ok(Self::HostGate),
            Certification::QuorumBudget {
                validators: None,
                faults,
            } if roster.is_none() => Ok(match *faults {
                Some(f) => Self::Quorum {
                    validators: 3 * u64::from(f) + 1,
                    faults: f,
                    signatures: 2 * u64::from(f) + 1,
                    needs_roster: true,
                },
                None => Self::InstanceRoster,
            }),
            Certification::QuorumBudget { .. } => {
                let c = rule.resolve(roster)?;
                Ok(Self::Quorum {
                    validators: c.validators.len() as u64,
                    faults: c.faults,
                    signatures: c.quorum as u64,
                    needs_roster: false,
                })
            }
        }
    }
}

/// Two independently enforced batch caps over one fixed allocation. No
/// credits, transfers or equivocation. Never infer the allocation from an
/// amount field. This is a planning check, not an issuance authorisation.
pub fn safe_split(rights: u128, left: u128, right: u128) -> bool {
    left <= rights && right <= rights - left
}

/// Coordination at issuance, assuming the accepted genesis. An opening
/// allocation itself never implies that a reservation certificate exists.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Resource {
    pub field: String,
    pub ownership: Ownership,
    pub effect: &'static str,
    pub amount: String,
    pub certification: CertificationPlan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Observation {
    pub rule: &'static str,
    pub mode: &'static str,
    pub writers: Vec<String>,
    pub freeze: Option<(String, String)>,
}

#[derive(Default, Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct StatePlan {
    pub fields: BTreeMap<String, Observation>,
    pub thresholds: BTreeMap<String, String>,
    pub domains: BTreeMap<String, Vec<String>>,
}

fn mode(rule: &Rule) -> &'static str {
    match rule {
        Rule::Initial { .. } | Rule::Context { .. } => "sealed",
        Rule::SetUnion { .. }
        | Rule::Exists { .. }
        | Rule::Count { .. }
        | Rule::Events { .. }
        | Rule::Progress { .. } => "grow-only carrier",
        Rule::Lift(l) if l.projection.as_ref().is_some_and(|p| !p.stable) => "revisable projection",
        Rule::Lift(_) => "lattice",
        Rule::BoundedCounter(_) => "bounded resource",
        Rule::LwwMap { .. } | Rule::LwwPerSigner { .. } | Rule::LwwRegister { .. } => {
            "revisable, trusted host clock"
        }
        Rule::Counter { .. }
        | Rule::Values { .. }
        | Rule::ValuesPerKey { .. }
        | Rule::ObservedSet { .. }
        | Rule::Sum { .. }
        | Rule::Histogram { .. } => "snapshot",
    }
}

fn resource(
    acts: &mut BTreeMap<String, Operation>,
    name: &str,
    c: &CounterRule,
    roster: Option<&[String]>,
) -> Result<(), String> {
    let cert = CertificationPlan::resolve(&c.certification, roster)?;
    let mut add = |verb: &str, amount: &str, effect| -> Result<(), String> {
        let op = acts
            .get_mut(verb)
            .ok_or_else(|| format!("missing resource verb {verb}"))?;
        op.resources.push(Resource {
            field: name.into(),
            ownership: c.ownership,
            effect,
            amount: amount.into(),
            certification: cert.clone(),
        });
        Ok(())
    };
    add(
        &c.increment.0,
        &c.increment.1,
        if c.ceiling.is_some() {
            "consume headroom"
        } else {
            "issuer mint"
        },
    )?;
    add(&c.decrement.0, &c.decrement.1, "consume rights")?;
    if let Some((verb, _, key)) = &c.transfer {
        add(verb, key, "transfer rights")?;
    }
    if let Some((verb, _, key)) = &c.transfer_headroom {
        add(verb, key, "transfer headroom")?;
    }
    Ok(())
}

pub(super) fn analyse(
    d: &Dialect,
    acts: &mut BTreeMap<String, Operation>,
    roster: Option<&[String]>,
) -> Result<StatePlan, String> {
    let mut out = StatePlan::default();
    let Some(state) = &d.state else {
        return Ok(out);
    };
    for entry in &state.entries {
        match entry {
            Entry::Field { name, rule } => {
                let freeze = state
                    .freezes()
                    .find(|(f, _, _)| f == name)
                    .map(|(_, verb, policy)| (verb.into(), policy.as_str().into()));
                out.fields.insert(
                    name.clone(),
                    Observation {
                        rule: rule.head(),
                        mode: mode(rule),
                        writers: rule.verbs().into_iter().map(String::from).collect(),
                        freeze,
                    },
                );
                if let Rule::BoundedCounter(c) = rule {
                    resource(acts, name, c, roster)?;
                }
            }
            Entry::Threshold {
                name,
                field,
                elements,
            } => {
                let alternatives: Vec<_> = elements.iter().map(|e| e.wire()).collect();
                out.thresholds.insert(
                    name.clone(),
                    format!("{field} {}", alternatives.join(" or ")),
                );
            }
            Entry::Condition { name, condition } => {
                out.thresholds
                    .insert(name.clone(), serialize(&condition.to_sexpr()));
            }
            Entry::Domain { verb, key, field } => {
                out.domains
                    .entry(verb.clone())
                    .or_default()
                    .push(format!(":{key} in {field}"));
            }
            Entry::Freeze { field, verb, .. } => {
                let op = acts
                    .get_mut(repeat_base_name(verb))
                    .ok_or_else(|| format!("missing freeze verb {verb}"))?;
                op.freezes.push(field.clone());
            }
            Entry::Lattice(_) => (),
        }
    }
    Ok(out)
}
