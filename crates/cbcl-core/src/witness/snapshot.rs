use super::*;
use crate::state::{fold, Act, Value};

/// Created only by folding a source transcript. Untrusted serialised
/// aggregates are deliberately not accepted by the evidence store.
#[derive(Debug, PartialEq, Eq)]
pub struct StateSnapshot {
    pin: String,
    // Only admission can attach provenance to a snapshot. A raw fold
    // over host-supplied acts cannot attest acceptance by a monitor.
    pub(crate) source: Option<(String, String, String)>,
    pub(crate) members: BTreeSet<Atom>,
}

impl StateSnapshot {
    pub fn pin(&self) -> &str {
        &self.pin
    }
}

/// Materialise one set from an already authenticated and admitted history.
/// The consuming dialect pins the complete result, including its source,
/// field and exact set of act identities. Never queries live thread state.
pub fn state_snapshot(
    d: &Dialect,
    thread: &str,
    acts: &[Act],
    field: &str,
) -> Result<StateSnapshot, String> {
    let mut ids = BTreeMap::new();
    for act in acts {
        act.validate_identity()?;
        crate::r7::verify_state_shape(d, &act.message)
            .map_err(|e| alloc::format!("invalid source state shape: {e}"))?;
        if act.simple().thread() != Some(thread) || ids.insert(&act.address, &act.signer).is_some()
        {
            return Err("wrong thread or duplicate snapshot act".into());
        }
    }
    if acts.is_empty()
        || acts
            .iter()
            .flat_map(|a| &a.predecessors)
            .any(|id| !ids.contains_key(id))
    {
        return Err("source snapshot requires a nonempty, causally closed history".into());
    }
    let state = fold(
        d.state.as_ref().ok_or("source has no state")?,
        d.causal_protocol.as_ref(),
        acts,
    );
    let Some((_, Value::Set(values))) = state.into_iter().find(|(name, _)| name == field) else {
        return Err("expected a set-valued source field".into());
    };
    let mut members = BTreeSet::new();
    for value in values {
        members.insert(match value {
            Value::Str(v) => Atom::Str(v),
            Value::Bool(v) => Atom::Bool(v),
            Value::Int(v) => Atom::Num(v.try_into().map_err(|_| "snapshot integer overflow")?),
            _ => return Err("unsupported snapshot value".into()),
        });
    }
    let projection = SExpr::List(vec![
        symbol("cbcl-state-set-v1"),
        string(&dialect_hash(d)),
        string(thread),
        symbol(field),
        SExpr::List(
            ids.into_iter()
                .map(|(id, signer)| SExpr::List(vec![string(id), string(signer)]))
                .collect(),
        ),
        SExpr::List(members.iter().cloned().map(SExpr::Atom).collect()),
    ]);
    Ok(StateSnapshot {
        pin: address(&projection),
        source: None,
        members,
    })
}

pub(super) fn member(set: Option<&Set<'_>>, value: &Atom, objects: &Evidence) -> Verdict {
    match set {
        Some(Set::Literal(values)) => Verdict::check(values.contains(value)),
        Some(Set::Snapshot(pin)) => objects
            .snapshots
            .get(*pin)
            .map_or(Unknown, |s| Verdict::check(s.members.contains(value))),
        None => Invalid,
    }
}
