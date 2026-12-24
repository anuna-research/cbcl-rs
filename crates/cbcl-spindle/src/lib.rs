//! In-band CBCL witness language for a bounded, single-head fragment of SPL.
//! The language name `spindle` denotes this version's fixed semantics.
//! The adapter binds typed CBCL data and grounds finite rules. Spindle owns
//! inference, priority, permission, prohibition and explicit negation.
#![forbid(unsafe_code)]

use cbcl_core::witness::{Check, Language, LanguageCheck, NoProfiles, Profiles, Verdict};
use spindle_core::{conclusion::ConclusionType, literal::Literal, reason::reason};
mod policy;
use policy::Policy;

/// Install the Spindle language alongside any existing verifier. Only the
/// explicitly selected language is intercepted. Unknown never falls through.
pub struct Spindle<P = NoProfiles>(pub P);

impl Spindle {
    pub fn new() -> Self {
        Self(NoProfiles)
    }
}

impl<P: Profiles> Profiles for Spindle<P> {
    fn verify(&self, request: &Check<'_>) -> Verdict {
        self.0.verify(request)
    }

    fn validate_language(
        &self,
        language: &Language<'_>,
        has_set: &dyn Fn(&str) -> bool,
    ) -> Result<(), String> {
        if language.name != "spindle" {
            return self.0.validate_language(language, has_set);
        }
        let policy = Policy::parse(language)?;
        for (_, set, _) in &policy.imports {
            let policy::Source::Set(set) = set else {
                continue;
            };
            if !has_set(set) {
                return Err(format!("undeclared Spindle input set {set}"));
            }
        }
        Ok(())
    }

    fn verify_language(&self, request: &LanguageCheck<'_>) -> Verdict {
        if request.language.name != "spindle" {
            return self.0.verify_language(request);
        }
        verify(request).unwrap_or_else(|v| v)
    }
}

impl Default for Spindle {
    fn default() -> Self {
        Self::new()
    }
}

fn verify(request: &LanguageCheck<'_>) -> Result<Verdict, Verdict> {
    // No unsigned or presenter-selected SPL facts. The language has no
    // per-subject proof object. The theory and all source cuts are pinned.
    if request.evidence()?.is_some() {
        return Err(Verdict::Invalid);
    }
    let policy = Policy::parse(&request.language).map_err(|_| Verdict::Invalid)?;
    let (theory, goal) = policy.instantiate(request)?;
    let conclusions = reason(&theory).map_err(|_| Verdict::Invalid)?;
    Ok(decide(
        &goal,
        conclusions.iter().map(|c| (c.conclusion_type, &c.literal)),
    ))
}

fn decide<'a>(
    goal: &Literal,
    conclusions: impl Iterator<Item = (ConclusionType, &'a Literal)>,
) -> Verdict {
    use ConclusionType::*;
    let goal = goal.deontic_normalized();
    let mut flags = 0;
    for (tag, literal) in conclusions {
        let l = literal.deontic_normalized();
        if l == goal {
            flags |= match tag {
                DefinitelyProvable => 1,
                DefeasiblyProvable => 2,
                DefeasiblyNotProvable => 4,
                // A lack of strict proof is compatible with a default.
                DefinitelyNotProvable => 0,
            };
        } else if tag.is_positive() && goal.opposes(&l) {
            flags |= 8;
        }
    }
    decision(flags)
}

// Index bits: +D, +d, -d, positive opposing conclusion. The Lean proof
// checks this exact table, including inconsistent and incomplete inputs.
fn decision(flags: usize) -> Verdict {
    match include_bytes!("decision.table")[flags] {
        b'V' => Verdict::Valid,
        b'U' => Verdict::Unknown,
        _ => Verdict::Invalid,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_native_mask_and_reordering() {
        use ConclusionType::*;
        let mut goal = Literal::simple("mint");
        goal.mode = spindle_core::mode::Mode::permission();
        let mut opponent = goal.clone();
        opponent.mode = spindle_core::mode::Mode::forbidden();
        for bits in 0..16 {
            let mut conclusions = vec![(DefinitelyNotProvable, &goal)];
            for (bit, tag, literal) in [
                (1, DefinitelyProvable, &goal),
                (2, DefeasiblyProvable, &goal),
                (4, DefeasiblyNotProvable, &goal),
                (8, DefinitelyProvable, &opponent),
            ] {
                if bits & bit != 0 {
                    conclusions.push((tag, literal));
                }
            }
            let expected = if bits & 12 != 0 {
                Verdict::Invalid
            } else if bits & 3 != 0 {
                Verdict::Valid
            } else {
                Verdict::Unknown
            };
            assert_eq!(decision(bits), expected);
            assert_eq!(decide(&goal, conclusions.iter().copied()), expected);
            assert_eq!(
                decide(&goal, conclusions.into_iter().rev().cycle().take(12)),
                expected
            );
        }
    }
}
