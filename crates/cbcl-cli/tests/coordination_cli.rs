use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

fn run(text: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_cbcl-cli"))
        .args(["analyse", "coordination"])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn command_reports_host_gates_and_concrete_or_symbolic_quorums() {
    let text = include_str!("../../../dialects/example-quorum-coin.cbcl");
    let symbolic = run(text, &[]);
    assert!(symbolic.status.success());
    assert!(String::from_utf8(symbolic.stdout)
        .unwrap()
        .contains("2f+1 of 3f+1"));
    let bound = run(text, &["--json", "--validators", "@a,@b,@c,@d"]);
    assert!(bound.status.success());
    let report: serde_json::Value = serde_json::from_slice(&bound.stdout).unwrap();
    let cert = &report["acts"]["pay"]["resources"][0]["certification"];
    assert_eq!(cert["signatures"], 3);
    assert_eq!(cert["validators"], 4);
    assert!(!run(text, &["--validators", "@a,@a"]).status.success());
    let ordinary = run(include_str!("../../../dialects/example-coin.cbcl"), &[]);
    assert!(String::from_utf8(ordinary.stdout)
        .unwrap()
        .contains("host gate per account"));
}

#[test]
fn validates_the_bundle_before_reporting_its_leaf() {
    let source = include_str!("../../cbcl-spindle/examples/accreditation.cbcl");
    let consumer = include_str!("../../cbcl-spindle/examples/thread-treasury.cbcl");
    let invalid = run(consumer, &["--json"]);
    assert!(!invalid.status.success());
    assert!(invalid.stdout.is_empty());
    assert!(String::from_utf8(invalid.stderr)
        .unwrap()
        .contains("unknown thread dialect"));
    let bundle = format!("(dialects {source} {consumer})");
    let out = run(&bundle, &[]);
    assert!(out.status.success());
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("historical registry.issuers at (content :cut)"));
    assert!(text.contains("verifier mint-policy uses spindle"));
    assert!(text.contains("opaque beyond its declared inputs"));
}
