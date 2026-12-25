//! Immutable inputs supplied by the host, indexed by canonical address.
use super::{address, list, Dependency, StateSnapshot, Trace, Verdict};
use alloc::{
    collections::{btree_map::Entry, BTreeMap},
    string::String,
};
use cbcl_core::{
    multihash,
    sexpr::{Atom, SExpr},
    threads::ThreadRoot,
    witness,
};

/// Append-only, content-checked dependencies for deterministic replay.
#[derive(Default)]
pub struct Evidence {
    pub(crate) roots: BTreeMap<String, ThreadRoot>,
    objects: BTreeMap<String, SExpr>,
    pub(crate) snapshots: BTreeMap<String, StateSnapshot>,
}

impl Evidence {
    pub fn insert(&mut self, pin: &str, object: SExpr) -> Result<(), String> {
        if !witness::bounded_attachment(&object) || address(&object) != pin {
            return Err("wrong or oversized witness object".into());
        }
        self.objects.entry(pin.into()).or_insert(object);
        Ok(())
    }

    /// A byte object cannot stand in for a replayed state set.
    pub fn insert_snapshot(&mut self, pin: &str, snapshot: StateSnapshot) -> Result<(), String> {
        if pin != snapshot.pin() {
            return Err("wrong state snapshot".into());
        }
        // A monitor can add provenance to the same immutable projection.
        // A raw snapshot can never erase this proof or replace the members.
        match self.snapshots.entry(pin.into()) {
            Entry::Vacant(entry) => {
                entry.insert(snapshot);
                Ok(())
            }
            Entry::Occupied(mut entry) => entry.get_mut().merge(snapshot),
        }
    }

    pub fn insert_thread(&mut self, root: ThreadRoot) -> Result<(), String> {
        match self.roots.entry(root.address()) {
            Entry::Vacant(entry) => {
                entry.insert(root);
            }
            Entry::Occupied(entry) if entry.get() != &root => {
                return Err("conflicting sealed root".into())
            }
            Entry::Occupied(_) => {}
        }
        Ok(())
    }

    pub(super) fn resolve<'a>(
        &'a self,
        x: &'a SExpr,
        trace: &mut Trace,
    ) -> Result<&'a SExpr, Verdict> {
        match list(x).map_err(|_| trace.invalid("malformed evidence object"))? {
            [op, data] if op.is_symbol("inline") => Ok(data),
            [op, SExpr::Atom(Atom::Str(pin))]
                if op.is_symbol("ref") && multihash::decode(pin).is_some() =>
            {
                self.objects
                    .get(pin)
                    .ok_or_else(|| trace.missing(|| Dependency::Evidence(pin.clone())))
            }
            _ => Err(trace.invalid("expected inline evidence or a canonical reference")),
        }
    }
}
