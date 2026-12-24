//! Synchronous iteration from the least verdict. One round admits leaves,
//! then one more dependency layer. A simple path uses at most n vertices.
//! Any remaining circular justification stays invalid, even with a missing
//! sibling. See LeanCbcl.Threads for the induction and completeness proof.
use super::{Invalid, Verdict};
use alloc::{vec, vec::Vec};

pub(super) struct Node {
    pub local: Verdict,
    pub deps: Vec<usize>,
}

pub(super) fn evaluate(nodes: &[Node]) -> Verdict {
    let mut previous = vec![Invalid; nodes.len()];
    let mut next = previous.clone();
    for _ in 0..nodes.len() {
        for (out, node) in next.iter_mut().zip(nodes) {
            *out = node
                .deps
                .iter()
                .fold(node.local, |value, &i| value.min(previous[i]));
        }
        core::mem::swap(&mut previous, &mut next);
    }
    previous[0]
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use Verdict::{Unknown, Valid};

    #[test]
    fn boundary_chain_and_cycle() {
        let mut nodes = vec![Node {
            local: Valid,
            deps: vec![],
        }];
        for i in 1..super::super::MAX_ROOTS {
            nodes[i - 1].deps.push(i);
            nodes.push(Node {
                local: Valid,
                deps: vec![],
            });
        }
        assert_eq!(evaluate(&nodes), Valid);
        let last = nodes.last_mut().unwrap();
        last.local = Unknown;
        assert_eq!(evaluate(&nodes), Unknown);
        nodes.last_mut().unwrap().deps.push(0);
        assert_eq!(evaluate(&nodes), Invalid);
    }

    #[test]
    #[ignore = "live Lean comparison, run in the proof workflow"]
    fn cross_thread_oracle() {
        let output = std::process::Command::new("lake")
            .args(["env", "lean", "--run", "ThreadsOracle.lean"])
            .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            std::string::String::from_utf8_lossy(&output.stderr)
        );
        let mut expected = output
            .stdout
            .into_iter()
            .filter(|v| !v.is_ascii_whitespace());
        let mut count = 0;
        for n in 1..=3usize {
            for bits in 0..(1 << (n * n)) {
                for values in 0..3usize.pow(n as u32) {
                    let nodes = (0..n)
                        .map(|i| Node {
                            local: [Invalid, Unknown, Valid][(values / 3usize.pow(i as u32)) % 3],
                            deps: (0..n).filter(|j| bits & (1 << (n * i + j)) != 0).collect(),
                        })
                        .collect::<Vec<_>>();
                    let got = match evaluate(&nodes) {
                        Invalid => b'I',
                        Unknown => b'U',
                        Valid => b'V',
                    };
                    assert_eq!(
                        Some(got),
                        expected.next(),
                        "n={n} edges={bits} verdicts={values}"
                    );
                    count += 1;
                }
            }
        }
        assert_eq!(count, 13974);
        assert!(expected.next().is_none());
    }
}
