//! Isolated Spindle adapter. Validation, grounding and reasoning all run under fuel.
use cbcl_witness_wasm::{abi::Request, Verdict};
use spindle_core::{conclusion::ConclusionType, literal::Literal, reason::reason};
mod bindings;
pub mod inspection;
mod policy;
use policy::Policy;
cbcl_witness_wasm::witness_adapter!(verify, report);
cbcl_witness_wasm::inspection_adapter!(inspection::describe, inspection::check);

pub fn verify(request: Request) -> Verdict {
    let Ok(policy) = Policy::parse(&request.name, &request.policy) else {
        report(1);
        return Verdict::Invalid;
    };
    evaluate(policy, &request).unwrap_or_else(|v| v)
}

fn evaluate(policy: Policy<'_>, request: &Request) -> Result<Verdict, Verdict> {
    if !matches!(&request.evidence,cbcl_core::sexpr::SExpr::List(xs) if xs.is_empty()) {
        report(2);
        return Err(Verdict::Invalid);
    }
    let bindings = policy.bind(request).ok_or_else(|| {
        report(8);
        Verdict::Invalid
    })?;
    let (theory, goal) = policy.instantiate(bindings).inspect_err(|_| report(3))?;
    let conclusions = reason(&theory).map_err(|_| {
        report(4);
        Verdict::Invalid
    })?;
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
    let verdict = decision(flags);
    match verdict {
        Verdict::Invalid if flags & 8 != 0 => report(5),
        Verdict::Invalid => report(6),
        Verdict::Unknown => report(7),
        Verdict::Valid => (),
    }
    verdict
}

// Index bits: +D, +d, -d, positive opposing conclusion. The Lean proof
// checks this exact table, including inconsistent and incomplete inputs.
fn decision(flags: usize) -> Verdict {
    match include_bytes!("../../src/decision.table")[flags] {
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
