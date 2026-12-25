//! Independent replay of the transitive closure of sealed thread roots.
use crate::{self as witness, Evidence, Profiles, Verdict};
use alloc::{collections::BTreeMap, string::String, vec, vec::Vec};
use cbcl_core::{
    dialect::Dialect,
    role::Cast,
    store::ContentHash,
    threads::{complete, ThreadRoot},
};
use Verdict::*;

mod graph;
use graph::Node;
const MAX_ROOTS: usize = 256;

impl Evidence {
    pub fn insert_thread(&mut self, root: ThreadRoot) -> Result<(), String> {
        let pin = root.address();
        if let Some(old) = self.roots.get(&pin) {
            if old != &root {
                return Err("conflicting sealed root".into());
            }
        } else {
            self.roots.insert(pin, root);
        }
        Ok(())
    }
}

/// Compile only the reachable closure. Intern addresses before expansion so a
/// diamond has one node per root and cycles never recurse through the host.
pub(crate) fn verify(
    local: Verdict,
    d: &Dialect,
    cast: &Cast,
    root: &ContentHash,
    objects: &Evidence,
    profiles: &dyn Profiles,
    trace: &mut witness::Trace,
) -> Verdict {
    use witness::{Dependency, Frame};
    if !complete(d, cast) {
        return trace.invalid("incomplete thread bindings");
    }
    if d.threads.is_empty() {
        return local;
    }
    let roots = &objects.roots;
    let mut ids = BTreeMap::from([(root.0.as_str(), 0)]);
    let mut order = vec![root.0.as_str()];
    let mut nodes = Vec::new();
    while nodes.len() < order.len() {
        let pin = order[nodes.len()];
        let (decls, bindings, mut value) = if nodes.is_empty() {
            (d, cast, local)
        } else if let Some(child) = roots.get(pin) {
            let mark = trace.mark();
            let address = ContentHash(pin.into());
            let local = match cbcl_core::witness::Request::prepare(
                child.dialect(),
                child.message(),
                child.cast(),
                &address,
            ) {
                Ok(Some(request)) => witness::verify_local(&request, objects, profiles, trace),
                Ok(None) => Verdict::Valid,
                Err(e) => witness::envelope_error(e, child.message(), trace),
            };
            trace.wrap(mark, || Frame::Thread(pin.into()));
            (child.dialect(), child.cast(), local)
        } else {
            nodes.push(Node {
                local: trace.missing(|| Dependency::Thread(pin.into())),
                deps: Vec::new(),
            });
            continue;
        };
        let mut deps = Vec::new();
        for t in &decls.threads {
            let Some(address) = bindings.threads.get(&t.name) else {
                return trace.invalid("missing sealed thread binding");
            };
            if let Some(child) = roots.get(address) {
                // AdmissionMonitor checked the installed hash and the root's
                // :dialect against the same canonical bytes before export.
                if child.dialect().hash.as_deref() != Some(t.dialect.as_str()) {
                    let mark = trace.mark();
                    value =
                        trace.invalid("source dialect does not match the pinned thread dialect");
                    trace.wrap(mark, || Frame::Thread(address.clone()));
                }
            }
            let id = *ids.entry(address.as_str()).or_insert_with(|| {
                order.push(address);
                order.len() - 1
            });
            if order.len() > MAX_ROOTS {
                return trace.invalid("too many reachable thread roots");
            }
            deps.push(id);
        }
        nodes.push(Node { local: value, deps });
    }
    let result = graph::evaluate(&nodes);
    if result == Invalid && nodes.iter().all(|node| node.local != Invalid) {
        trace.invalid("circular thread justification");
    }
    result
}

/// A verifier sees only names sealed in its own root. A supplied digest
/// selects a historical observation and confers no freshness guarantee.
#[derive(Clone, Copy)]
pub struct BoundThreads<'a> {
    cast: &'a Cast,
    objects: &'a Evidence,
}

impl<'a> BoundThreads<'a> {
    /// Inspect a sealed cast with its authenticated source records. This does not establish admission.
    pub fn new(cast: &'a Cast, objects: &'a Evidence) -> Self {
        Self { cast, objects }
    }

    pub fn address(&self, name: &str) -> Result<&'a str, Verdict> {
        self.cast
            .threads
            .get(name)
            .map(String::as_str)
            .ok_or(Invalid)
    }

    pub fn root(&self, name: &str) -> Result<&'a ThreadRoot, Verdict> {
        self.objects.roots.get(self.address(name)?).ok_or(Unknown)
    }

    /// The pin commits to the complete source cut. Check provenance separately
    /// so an equally populated set from another field or thread cannot stand in.
    pub fn snapshot(
        &self,
        name: &str,
        field: &str,
        pin: &str,
    ) -> Result<&'a witness::StateSnapshot, Verdict> {
        if cbcl_core::multihash::decode(pin).is_none() {
            return Err(Invalid);
        }
        let root = self.root(name)?;
        let snapshot = self.objects.snapshots.get(pin).ok_or(Unknown)?;
        let (address, hash, source_field) = snapshot.source.as_ref().ok_or(Unknown)?;
        if address != self.address(name)?
            || Some(hash) != root.dialect().hash.as_ref()
            || source_field != field
        {
            return Err(Invalid);
        }
        Ok(snapshot)
    }
}
