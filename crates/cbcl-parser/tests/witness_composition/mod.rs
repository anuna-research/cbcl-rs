use super::*;
use std::cell::RefCell;
use Verdict::*;

const PIN: &str = "f12200000000000000000000000000000000000000000000000000000000000000000";

#[derive(Default)]
struct Calls(RefCell<Vec<String>>);
impl Verifier for Calls {
    fn verify(&self, r: &Request<'_>) -> Verdict {
        let [id, mode] = r.obligation.policy else {
            panic!("expected two opaque atoms")
        };
        assert_eq!(r.obligation.language, "probe");
        assert_eq!(r.signer, "@alice");
        assert!(!cbcl_core::state::keyword_fields(r.simple).contains_key("witness"));
        self.0.borrow_mut().push(id.to_string());
        if r.obligation.pin != PIN {
            assert!(mode.is_symbol("missing"));
            Unknown
        } else if r.evidence != id || mode.is_symbol("invalid") {
            Invalid
        } else if mode.is_symbol("unknown") {
            Unknown
        } else {
            assert!(mode.is_symbol("valid"));
            Valid
        }
    }
}

fn call(id: &str, mode: &str) -> String {
    format!(r#"(lang probe :pin "{PIN}" {id} {mode})"#)
}

fn act(expr: &str, evidence: &str) -> (Dialect, Message) {
    fixture(
        &format!("(witness publish {expr})"),
        "",
        &format!(":witness {evidence}"),
    )
}

#[test]
fn decisive_results_skip_calls_but_never_skip_structure() {
    let a = call("a", "valid");
    let b = call("b", "invalid");
    let c = call("c", "unknown");
    for (expr, data, want, trace) in [
        (format!("(or {a} {b})"), "(a b)", Valid, "a"),
        (format!("(and {b} {a})"), "(b a)", Invalid, "b"),
        (format!("(or {c} {a})"), "(c a)", Valid, "ca"),
        (format!("(and {c} {b})"), "(c b)", Invalid, "cb"),
        (
            format!("(and {a} (or {c} {b}))"),
            "(a (c b))",
            Unknown,
            "acb",
        ),
        (format!("(or {a} (and {b} {c}))"), "(a (b))", Invalid, ""),
        (format!("(or {a} {b})"), "(a b c)", Invalid, ""),
        (format!("(or {a} {b})"), "a", Invalid, ""),
        (format!("(and {a} {a})"), "(a b)", Invalid, "aa"),
    ] {
        let calls = Calls::default();
        assert_eq!(gate(&act(&expr, data), &calls), want, "{expr}");
        assert_eq!(calls.0.into_inner().concat(), trace, "{expr}");
    }
}

#[test]
fn structure_order_and_all_alternatives_are_signed() {
    let a = call("a", "valid");
    let b = call("b", "valid");
    let (d, m) = act(&format!("(or {a} {b})"), "(a b)");
    let (_, other) = act(&format!("(or {a} {b})"), "(a unused)");
    assert_ne!(wire_address(&m), wire_address(&other));
    let statement = |d: &Dialect, m: &Message| {
        witness::statement(d, m, &ContentHash(String::new()), Scope::Act).unwrap()
    };
    assert_eq!(statement(&d, &m), statement(&d, &other));
    for expr in [
        format!("(and {a} {b})"),
        format!("(or {b} {a})"),
        format!("(or {a} (or {b}))"),
        format!("(or {a} {a})"),
    ] {
        let (changed, msg) = act(&expr, "(a b)");
        assert_ne!(d.hash, changed.hash);
        assert_ne!(statement(&d, &m), statement(&changed, &msg));
    }
}

#[test]
fn all_calls_count_toward_the_limit_even_in_an_unreachable_arm() {
    let a = call("a", "valid");
    let source = |n| {
        format!(
            "(define demo (cbcl) @a (extend act (to) (tell to)) (witness act (or {a} (and {}))))",
            vec![a.as_str(); n].join(" ")
        )
    };
    let d = install(&source(witness::MAX_CALLS - 1));
    assert_eq!(
        witness::obligations(&d).unwrap()[&Some("act")]
            .leaves()
            .count(),
        witness::MAX_CALLS
    );
    let err = parse_and_install_dialect(&parse(&source(witness::MAX_CALLS)).unwrap())
        .err()
        .unwrap();
    assert!(err.contains("resource-limit"), "{err}");
    for bad in [
        "(and)",
        "(or)",
        "(and x)",
        "(not x)",
        "(all x)",
        "(any x)",
        "(lang unknown :pin \"bad\")",
    ] {
        let invalid = source(1).replacen(&a, bad, 1);
        assert!(
            parse_and_install_dialect(&parse(&invalid).unwrap()).is_err(),
            "{bad}"
        );
    }
}

#[test]
#[ignore = "requires lake build LeanCbcl.WitnessComposition"]
fn nested_witnesses_match_lean_on_acts_and_casts() {
    let run = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "WitnessCompositionOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .unwrap();
    let text = String::from_utf8(run.stdout).unwrap();
    assert!(
        run.status.success(),
        "{text}{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(text.lines().count(), 686);
    for row in text.lines() {
        let (expr, rest) = row.split_once('\t').unwrap();
        let (evidence, label) = rest.split_once('\t').unwrap();
        let expected = match label {
            "valid" => Valid,
            "invalid" => Invalid,
            "unknown" => Unknown,
            _ => panic!("{row}"),
        };
        for input in [
            act(expr, evidence),
            fixture(
                &format!("(witness cast {expr})"),
                &format!(":witness {evidence}"),
                "",
            ),
        ] {
            assert_eq!(gate(&input, &Calls::default()), expected, "{row}");
            let (d, m) = input;
            let mut monitor =
                Core::with_verifier(d, endpoint(), m, Auth, Calls::default()).unwrap();
            let result = monitor.step().unwrap().state;
            assert!(
                matches!(
                    (expected, &result),
                    (Valid, AdmissionState::Accepted)
                        | (Invalid, AdmissionState::Rejected(_))
                        | (Unknown, AdmissionState::Pending)
                ),
                "{row} {result:?}"
            );
        }
    }
}
