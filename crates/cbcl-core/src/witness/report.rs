//! Local observations of one verification. No host callback, guest replay,
//! raw proof data or second evaluator is involved.
use super::{Phase, Verdict, Verdict::*};
use alloc::{collections::BTreeSet, string::String, vec::Vec};
use core::fmt::{self, Display, Formatter};

/// A missing input, identified by its expected pin. A named source dialect
/// must come from the local trust policy, never from an untrusted peer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Dependency {
    Evidence(String),
    Snapshot(String),
    Thread(String),
    Module(String),
    TrustedDialect(String),
}

/// Path from the outer obligation to a particular failing check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Frame {
    Thread(String),
    Cast,
    Act(String),
    All(usize),
    Any(usize),
    Signer(String),
    Subject {
        role: String,
        key: String,
    },
    Projection {
        alias: String,
        field: String,
    },
    Verifier {
        name: String,
        adapter: String,
        phase: Phase,
    },
    Input(String),
    Set(String),
}

/// Only public identifiers and fixed descriptions belong here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason {
    Missing(Dependency),
    MissingAttachment,
    MissingProof,
    BadContent(Option<String>),
    BadField(String),
    NotMember,
    NotEqual,
    NotDistinct,
    ScopeBudget,
    FuelExhausted(u64),
    Trap,
    InvalidReturn,
    Rejected,
    Inconclusive,
    Adapter { code: u32, message: &'static str },
    InvalidInput(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub path: Vec<Frame>,
    pub reason: Reason,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationReport {
    pub verdict: Verdict,
    /// Only blockers for the final verdict. An accepted alternative erases
    /// problems from the other alternatives.
    pub explanation: Vec<Diagnostic>,
    /// The verdict is complete even if the diagnostic list was capped.
    pub truncated: bool,
}

impl VerificationReport {
    /// Unique, currently visible blockers in stable order. Re-evaluate after
    /// supplying them. An inconclusive answer may have no missing object.
    pub fn missing(&self) -> impl Iterator<Item = &Dependency> {
        self.explanation
            .iter()
            .filter_map(|d| match &d.reason {
                Reason::Missing(dep) if self.verdict == Unknown => Some(dep),
                _ => None,
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
    }
}

impl Display for VerificationReport {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.verdict)?;
        for d in &self.explanation {
            write!(f, "\n  ")?;
            for frame in &d.path {
                match frame {
                    Frame::Act(name) => write!(f, "act {name}")?,
                    Frame::Cast => write!(f, "cast")?,
                    Frame::Thread(pin) => write!(f, "thread {pin}")?,
                    Frame::All(n) => write!(f, "all[{n}]")?,
                    Frame::Any(n) => write!(f, "any[{n}]")?,
                    Frame::Signer(key) => write!(f, "signer {key}")?,
                    Frame::Subject { role, key } => write!(f, "{role} {key}")?,
                    Frame::Projection { alias, field } => write!(f, "{alias}.{field}")?,
                    Frame::Verifier {
                        name,
                        adapter,
                        phase,
                    } => {
                        let action = match phase {
                            Phase::Validate => "validate",
                            Phase::Verify => "verify",
                        };
                        write!(f, "{action} {name} ({adapter})")?
                    }
                    Frame::Input(name) => write!(f, "from {name}")?,
                    Frame::Set(name) => write!(f, "set {name}")?,
                }
                write!(f, " → ")?;
            }
            use Reason::*;
            match &d.reason {
                Missing(dep) => match dep {
                    Dependency::Evidence(pin) => write!(f, "missing evidence {pin}")?,
                    Dependency::Snapshot(pin) => write!(f, "missing verified snapshot {pin}")?,
                    Dependency::Thread(pin) => write!(f, "missing thread root {pin}")?,
                    Dependency::Module(pin) => write!(f, "missing pinned module {pin}")?,
                    Dependency::TrustedDialect(name) => {
                        write!(f, "missing trusted dialect binding for {name}")?
                    }
                },
                MissingAttachment => write!(f, "missing :witness attachment")?,
                MissingProof => write!(f, "missing proof under the verifier's name")?,
                BadContent(Some(k)) => write!(f, "missing, ambiguous or oversized act field :{k}")?,
                BadContent(None) => write!(f, "invalid act payload")?,
                BadField(k) => write!(f, "missing or invalid witness field :{k}")?,
                NotMember => write!(f, "value is outside the set")?,
                NotEqual => write!(f, "values differ")?,
                NotDistinct => write!(f, "duplicate value")?,
                ScopeBudget => write!(f, "verification pass limit exceeded")?,
                FuelExhausted(n) => write!(f, "exhausted the allowance of {n} fuel units")?,
                Trap => write!(f, "module trapped or failed to execute")?,
                InvalidReturn => write!(f, "invalid module return code")?,
                Rejected => write!(f, "adapter rejected the check")?,
                Inconclusive => write!(f, "adapter could not decide")?,
                Adapter { message, .. } | InvalidInput(message) => write!(f, "{message}")?,
            }
        }
        if self.truncated {
            write!(f, "\n  Additional diagnostics omitted")?;
        }
        Ok(())
    }
}

// Keep pending and invalid findings separate until the enclosing rule
// decides. A long run of rejected alternatives must not crowd the one
// missing dependency out of the report.
#[derive(Default)]
struct Findings {
    items: Vec<Diagnostic>,
    truncated: bool,
}

impl Findings {
    fn mark(&self) -> (usize, bool) {
        (self.items.len(), self.truncated)
    }

    fn restore(&mut self, mark: (usize, bool)) {
        self.items.truncate(mark.0);
        self.truncated = mark.1;
    }

    fn push(&mut self, reason: impl FnOnce() -> Reason) {
        if self.items.len() < 128 {
            self.items.push(Diagnostic {
                path: Vec::new(),
                reason: reason(),
            });
        } else {
            self.truncated = true;
        }
    }
}

/// The ordinary verifier uses a disabled trace. It never constructs
/// diagnostics or copies path identifiers.
#[derive(Default)]
pub(crate) struct Trace {
    enabled: bool,
    invalid: Findings,
    pending: Findings,
}

#[derive(Clone, Copy)]
pub(crate) struct Mark {
    invalid: (usize, bool),
    pending: (usize, bool),
}

impl Trace {
    pub(super) fn recording() -> Self {
        Self {
            enabled: true,
            ..Self::default()
        }
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark {
            invalid: self.invalid.mark(),
            pending: self.pending.mark(),
        }
    }

    pub(crate) fn note(&mut self, v: Verdict, reason: impl FnOnce() -> Reason) -> Verdict {
        if self.enabled {
            match v {
                Invalid => self.invalid.push(reason),
                Unknown => self.pending.push(reason),
                Valid => (),
            }
        }
        v
    }

    pub(crate) fn invalid(&mut self, message: &'static str) -> Verdict {
        self.note(Invalid, || Reason::InvalidInput(message))
    }

    pub(crate) fn missing(&mut self, dep: impl FnOnce() -> Dependency) -> Verdict {
        self.note(Unknown, || Reason::Missing(dep()))
    }

    pub(crate) fn wrap(&mut self, start: Mark, frame: impl Fn() -> Frame) {
        if !self.enabled {
            return;
        }
        for d in self.invalid.items[start.invalid.0..]
            .iter_mut()
            .chain(&mut self.pending.items[start.pending.0..])
        {
            d.path.push(frame());
        }
    }

    pub(crate) fn keep(&mut self, start: Mark, v: Verdict) {
        if !self.enabled {
            return;
        }
        if v != Invalid {
            self.invalid.restore(start.invalid);
        }
        if v != Unknown {
            self.pending.restore(start.pending);
        }
    }

    pub(super) fn finish(self, verdict: Verdict) -> VerificationReport {
        let mut findings = match verdict {
            Valid => Findings::default(),
            Invalid => self.invalid,
            Unknown => self.pending,
        };
        for d in &mut findings.items {
            d.path.reverse();
        }
        VerificationReport {
            verdict,
            explanation: findings.items,
            truncated: findings.truncated,
        }
    }
}
