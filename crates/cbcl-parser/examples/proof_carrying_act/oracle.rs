//! Differential test for the Lean CI job. The native path independently
//! parses, authenticates, selects fields and checks each certificate.
use super::*;
use std::{path::Path, process::Command};

#[test]
#[ignore = "requires lake build in lean-cbcl"]
fn matches_lean_witness_admission() {
    let run = Command::new("lake")
        .args(["env", "lean", "--run", "WitnessOracle.lean"])
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "Lean failed: {} {}",
        String::from_utf8_lossy(&run.stderr),
        String::from_utf8_lossy(&run.stdout)
    );
    let d = dialect();
    let cases = String::from_utf8(run.stdout).unwrap();
    assert_eq!(cases.lines().count(), 540);
    for line in cases.lines() {
        let fields: Vec<_> = line.split('\t').collect();
        let &[expected, mode, missing, graph, answer, path, labels] = fields.as_slice() else {
            panic!("bad oracle row: {line}")
        };
        let act = format!(
            r#"(signed @worker (lang routes (publish-result @dispatch
            :output {answer} :input {graph} :program shortest-path :thread "route-42" :caused-by begin)))"#
        );
        let mut challenge =
            witness::statement(&d, &message(&act), &ContentHash(String::new()), Scope::Act)
                .unwrap();
        if mode == "stale" {
            challenge = "other".into();
        }
        let proof = format!(r#"(route "{challenge}" {path} {labels})"#);
        let mut objects = Evidence::default();
        let msg = match mode {
            "omitted" => message(&act),
            "inline" | "stale" => attach(&act, &format!("(inline {proof})")),
            "pending" | "ref" => {
                let object = parse(&proof).unwrap();
                let pin = witness::address(&object);
                if mode == "ref" {
                    objects.insert(&pin, object).unwrap();
                }
                attach(&act, &format!(r#"(ref "{pin}")"#))
            }
            _ => panic!("unknown delivery mode: {mode}"),
        };
        let report = witness::explain(
            &d,
            &msg,
            &Default::default(),
            &ContentHash(String::new()),
            &objects,
            &Routes,
        );
        assert_eq!(
            report.missing().count(),
            missing.parse::<usize>().unwrap(),
            "{line}"
        );
        assert_eq!(
            report.explanation.is_empty(),
            expected == "accepted",
            "{report}"
        );
        let verdict = match replay(&d, msg, &objects) {
            Admission::Accepted => "accepted",
            Admission::Pending => "pending",
            Admission::Rejected(_) => "rejected",
        };
        assert_eq!(verdict, expected, "{line}");
        assert_eq!(
            match report.verdict {
                witness::Verdict::Valid => "accepted",
                witness::Verdict::Unknown => "pending",
                witness::Verdict::Invalid => "rejected",
            },
            expected,
            "{line}"
        );
    }
}
