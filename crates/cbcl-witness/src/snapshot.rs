use super::*;
use cbcl_core::state::{fold, state_schema, Act, ScalarType, StateType, Value};

/// Literal sets contain CBCL atoms. A folded projection retains its state
/// type even when empty. Each language defines its own representation.
pub enum SetInput<'a> {
    Literal(&'a BTreeSet<&'a Atom>),
    Snapshot(&'a StateSnapshot),
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Provenance {
    pub root: String,
    pub dialect: String,
    pub field: String,
}

/// Created only by folding a source transcript. Untrusted serialised
/// aggregates are deliberately not accepted by the evidence store.
#[derive(Debug, PartialEq, Eq)]
pub struct StateSnapshot {
    pin: String,
    // Only admission can attach provenance to a snapshot. A raw fold
    // over host-supplied acts cannot attest acceptance by a monitor.
    pub(super) source: Option<Provenance>,
    element_type: ScalarType,
    // The CBCL atom index supplies canonical pin order and built-in membership.
    // Language adapters receive the original typed state values.
    pub(super) members: BTreeMap<Atom, Value>,
}

impl StateSnapshot {
    /// Two deliveries of the same pin can differ only in whether the
    /// monitor has established the provenance of this cut.
    pub(super) fn merge(&mut self, other: Self) -> Result<(), String> {
        if self.element_type != other.element_type || self.members != other.members {
            return Err("conflicting state snapshot".into());
        }
        match (&self.source, other.source) {
            (Some(a), Some(b)) if *a != b => Err("conflicting state snapshot".into()),
            (None, source) => {
                self.source = source;
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub fn pin(&self) -> &str {
        &self.pin
    }

    pub fn element_type(&self) -> ScalarType {
        self.element_type
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &Value> {
        self.members.values()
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
        cbcl_core::r7::verify_state_shape(d, &act.message)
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
    let clause = d.state.as_ref().ok_or("source has no state")?;
    let element_type = state_schema(clause, &d.shapes)
        .into_iter()
        .find(|(name, _)| name == field)
        .and_then(|(_, ty)| {
            let ty = match ty {
                StateType::Snapshot { value, .. } | StateType::Context(value) => *value,
                other => other,
            };
            if let StateType::Set(t) = ty {
                Some(t)
            } else {
                None
            }
        })
        .ok_or("expected a set-valued source field")?;
    let state = fold(clause, d.causal_protocol.as_ref(), acts);
    let Some((_, Value::Set(values))) = state.into_iter().find(|(name, _)| name == field) else {
        return Err("expected a set-valued source field".into());
    };
    let mut members = BTreeMap::new();
    for value in values {
        use ScalarType as T;
        let atom = match (&value, element_type) {
            (Value::AgentKey(key), T::AgentKey) => Atom::Symbol(key.0.clone()),
            (Value::Str(v), T::Str | T::Hlc | T::Value) => Atom::Str(v.clone()),
            (Value::Bool(v), T::Bool | T::Value) => Atom::Bool(*v),
            (Value::Int(v), T::Int | T::Number | T::Value) => {
                Atom::Num((*v).try_into().map_err(|_| "snapshot integer overflow")?)
            }
            (Value::Float(v), T::Float | T::Number | T::Value) => Atom::Float(*v),
            (Value::Decimal(v), T::Decimal | T::Number | T::Value) => Atom::Decimal(v.clone()),
            _ => return Err("snapshot value does not match a supported scalar type".into()),
        };
        members.insert(atom, value);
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
        SExpr::List(members.keys().cloned().map(SExpr::Atom).collect()),
    ]);
    Ok(StateSnapshot {
        pin: address(&projection),
        source: None,
        element_type,
        members,
    })
}

pub(super) fn member(
    set: Option<&Set<'_>>,
    value: &Atom,
    objects: &Evidence,
    trace: &mut Trace,
) -> Verdict {
    let v = match set {
        Some(Set::Literal(values)) => Verdict::check(values.contains(value)),
        Some(Set::Snapshot(pin)) => objects.snapshots.get(*pin).map_or_else(
            || trace.missing(|| Dependency::Snapshot((*pin).into())),
            |s| Verdict::check(s.members.contains_key(value)),
        ),
        None => Invalid,
    };
    if v == Invalid {
        trace.note(v, || Reason::NotMember);
    }
    v
}
