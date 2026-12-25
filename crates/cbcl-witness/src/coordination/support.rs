//! Minimal positive supports. An atom means an independently checkable input
//! or a local guard. No truth values are guessed for unavailable objects.
use super::{BTreeMap, BTreeSet, Connective, Input, Vec};
use alloc::vec;

type Row = BTreeSet<usize>;
pub(super) struct Limit;

/// A disjunction of conjunctions, maintained as an antichain under inclusion.
pub(super) struct Supports(Vec<Row>);

impl Supports {
    pub(super) fn constant(value: bool) -> Self {
        Self(if value { vec![Row::new()] } else { Vec::new() })
    }

    pub(super) fn atom(id: usize) -> Self {
        Self(vec![Row::from([id])])
    }

    // A stronger alternative cannot make a disjunction true in a new world.
    fn insert(&mut self, row: Row, work: &mut usize) -> Result<(), Limit> {
        charge(work, row.len() + 1)?;
        for prior in &self.0 {
            charge(work, prior.len().min(row.len()) + 1)?;
            if prior.is_subset(&row) {
                return Ok(());
            }
        }
        self.0.retain(|prior| !row.is_subset(prior));
        self.0.push(row);
        Ok(())
    }

    pub(super) fn merge(
        mut self,
        rhs: Self,
        op: Connective,
        work: &mut usize,
    ) -> Result<Self, Limit> {
        if op == Connective::All {
            let mut result = Self::constant(false);
            for left in &self.0 {
                for right in &rhs.0 {
                    charge(work, left.len() + right.len())?;
                    result.insert(left.union(right).copied().collect(), work)?;
                }
            }
            Ok(result)
        } else {
            for row in rhs.0 {
                self.insert(row, work)?;
            }
            Ok(self)
        }
    }
}

// Bound both expansion and subset comparisons, even for small source trees.
// Exhaustion discards the entire scope. Never return a partial optimum.
fn charge(work: &mut usize, n: usize) -> Result<(), Limit> {
    *work = work.checked_sub(n).ok_or(Limit)?;
    Ok(())
}

/// The indices in each row refer to `atoms`. The empty row is true and
/// an empty family is false. Every row is an inclusion-minimal success.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct EvidencePlan {
    pub atoms: Vec<Input>,
    pub alternatives: Vec<Vec<usize>>,
    pub minimum_success: Option<usize>,
    pub decision: Vec<usize>,
}

impl EvidencePlan {
    pub(super) fn build(inputs: BTreeMap<Input, usize>, supports: Supports) -> Self {
        let used: BTreeSet<_> = supports.0.iter().flatten().copied().collect();
        let mut atoms = Vec::new();
        let mut remap = vec![0; inputs.len()];
        for (input, id) in inputs {
            if used.contains(&id) {
                remap[id] = atoms.len();
                atoms.push(input);
            }
        }
        let mut alternatives: Vec<_> = supports
            .0
            .into_iter()
            .map(|row| {
                let mut ids: Vec<_> = row.into_iter().map(|i| remap[i]).collect();
                ids.sort_unstable();
                ids
            })
            .collect();
        alternatives.sort();
        let mut plan = Self {
            atoms,
            alternatives,
            minimum_success: None,
            decision: Vec::new(),
        };
        plan.minimum_success = plan.minimum_with(|_| false);
        plan.decision = plan
            .atoms
            .iter()
            .enumerate()
            .filter_map(|(id, atom)| (!atom.local()).then_some(id))
            .collect();
        plan
    }

    /// Cheapest positive support, discounting inputs already available.
    /// Local guards are always observable for free. None means impossible.
    pub fn minimum_with(&self, available: impl Fn(&Input) -> bool) -> Option<usize> {
        self.alternatives
            .iter()
            .map(|row| {
                row.iter()
                    .filter(|&&i| {
                        let input = &self.atoms[i];
                        !input.local() && !available(input)
                    })
                    .count()
            })
            .min()
    }

    /// Return the true atoms of two worlds differing only in this input.
    /// The first passes, the second fails. This is a lower-bound certificate
    /// for the independent-input model, not a pair of signed transcripts.
    pub fn counterexample(&self, input: usize) -> Option<(&[usize], Vec<usize>)> {
        let row = self.alternatives.iter().find(|row| row.contains(&input))?;
        Some((row, row.iter().copied().filter(|i| *i != input).collect()))
    }
}
