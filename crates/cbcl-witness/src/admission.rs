//! Policy-aware convenience wrapper. Only the core monitor can admit a
//! candidate or export a sealed authenticated nomination.
use super::*;
use cbcl_core::{
    admission::{
        AdmissionError, AdmissionEvent, AdmissionGate, AdmissionMonitor as Core, AdmissionState,
        Supply,
    },
    role::Endpoint,
    state::Act,
    threads::ThreadRoot,
};
use core::ops::Deref;

/// Delivery only augments the immutable dependencies of an installed policy.
impl<P> Supply<ThreadRoot> for Policy<P> {
    fn supply(&mut self, root: ThreadRoot) -> Result<(), String> {
        self.evidence.insert_thread(root)
    }
}
impl<P> Supply<(&str, SExpr)> for Policy<P> {
    fn supply(&mut self, (pin, obj): (&str, SExpr)) -> Result<(), String> {
        self.evidence.insert(pin, obj)
    }
}
impl<P> Supply<(&str, StateSnapshot)> for Policy<P> {
    fn supply(&mut self, (pin, snapshot): (&str, StateSnapshot)) -> Result<(), String> {
        self.evidence.insert_snapshot(pin, snapshot)
    }
}

/// Full admission with a fixed reference interpreter and append-only evidence.
pub struct AdmissionMonitor<G, P = NoProfiles>(Core<G, Policy<P>>);

impl<G, P> Deref for AdmissionMonitor<G, P> {
    type Target = Core<G, Policy<P>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<G: AdmissionGate> AdmissionMonitor<G> {
    pub fn new(
        dialect: Dialect,
        endpoint: Endpoint,
        root: Message,
        gate: G,
    ) -> Result<Self, AdmissionError> {
        Self::with_profiles(dialect, endpoint, root, gate, NoProfiles)
    }
}
impl<G: AdmissionGate, P: Profiles> AdmissionMonitor<G, P> {
    pub fn with_profiles(
        dialect: Dialect,
        endpoint: Endpoint,
        root: Message,
        gate: G,
        profiles: P,
    ) -> Result<Self, AdmissionError> {
        validate_with_profiles(&dialect, &profiles).map_err(AdmissionError::Context)?;
        Core::with_verifier(
            dialect,
            endpoint,
            root,
            gate,
            Policy {
                profiles,
                evidence: Evidence::default(),
            },
        )
        .map(Self)
    }

    pub fn receive(&mut self, message: Message) -> Result<ContentHash, AdmissionError> {
        self.0.receive(message)
    }
    pub fn step(&mut self) -> Option<AdmissionEvent> {
        self.0.step()
    }
    pub fn drain_ready(&mut self) -> Vec<AdmissionEvent> {
        self.0.drain_ready()
    }

    pub fn provide_thread(&mut self, root: ThreadRoot) -> Result<(), String> {
        self.0.supply(root)
    }
    pub fn provide_evidence(&mut self, pin: &str, object: SExpr) -> Result<(), String> {
        self.0.supply((pin, object))
    }
    pub fn provide_snapshot(&mut self, pin: &str, snapshot: StateSnapshot) -> Result<(), String> {
        self.0.supply((pin, snapshot))
    }
    pub fn explain_witness(&self, hash: &ContentHash) -> Option<VerificationReport> {
        let policy = self.verifier();
        Some(explain(
            self.dialect(),
            self.received_message(hash)?,
            self.cast(),
            self.root(),
            &policy.evidence,
            &policy.profiles,
        ))
    }

    /// Only a locally replayed, authenticated cut acquires source provenance.
    pub fn thread_snapshot(&self, field: &str) -> Result<StateSnapshot, String> {
        if !matches!(self.state(self.root()), Some(AdmissionState::Accepted)) {
            return Err("thread root is not accepted".into());
        }
        let mut acts = Vec::new();
        for (hash, m) in self.accepted_messages() {
            let key = signer(self.dialect(), m).ok_or("ambiguous source signer")?;
            let act = Act::from_message(m.clone(), key)?;
            if act.address != hash.0 {
                return Err("source gate must return canonical state addresses".into());
            }
            acts.push(act);
        }
        let mut projection = state_snapshot(self.dialect(), &self.thread().0, &acts, field)?;
        projection.source = Some(snapshot::Provenance {
            root: self.root().0.clone(),
            dialect: dialect_hash(self.dialect()),
            field: field.into(),
        });
        Ok(projection)
    }
}
