//! Test the exported guest through real dialect installation and signed replay.
use super::*;
use cbcl_core::multikey::{Multikey, PublicKeyCodec};

fn with_policy(shape: &str, forms: &str) -> Dialect {
    let (header, _) = SOURCE.split_once("(witness review").unwrap();
    let header = match shape {
        "open" => header.replace("(shape review (require :organisation string))", ""),
        "cast" => header.to_string(),
        _ => header.replace(":organisation string", &format!(":organisation {shape}")),
    };
    let target = if shape == "cast" { "cast" } else { "review" };
    install(&format!(
        r#"{header}(witness {target} (lang {SAME_KEY_PROFILE} :pin "{}" {forms})))"#,
        module().semantics()
    ))
}

fn outcome(d: &Dialect, case: Case, other_subject: bool) -> &'static str {
    let v = generate(d, case, 2);
    let item = &v["reviews"][if other_subject { 3 } else { 0 }];
    match replay(d, &v, item).expect("authenticated signed review") {
        AdmissionState::Accepted => "accepted",
        AdmissionState::Rejected(CausalViolation::Witness { .. }) => "rejected",
        AdmissionState::Pending => "pending",
        other => panic!("unexpected failure outside the verifier: {other:?}"),
    }
}

#[test]
fn inspection_is_bound_to_the_pin_and_is_separate_from_admission() {
    let d = install(SOURCE);
    let m = module();
    let other = install(&SOURCE.replace(m.semantics(), &format!("f1220{}", "0".repeat(64))));
    assert_eq!(
        m.check(&other, Some("review")),
        Err(InspectionError::PinMismatch)
    );
    assert_eq!(
        m.describe(&other, Some("review"), None),
        Err(InspectionError::PinMismatch)
    );
    assert_eq!(outcome(&other, Case::Good, false), "pending");
    for call in ["(verify)", "(check :signer @me)", "(describe missing)"] {
        assert!(inspect(&d, &format!("(lang {SAME_KEY_PROFILE} {call})")).is_err());
    }
    assert!(inspect(&d, "(lang spindle (check))").is_err());
    let help = m.describe(&d, Some("review"), None).unwrap();
    for topic in [
        "describe",
        "check",
        "verify",
        "issuer",
        "at",
        "organisation",
        "signer",
        "witness",
    ] {
        let text = inspect(&d, &format!("(lang {SAME_KEY_PROFILE} (describe {topic}))")).unwrap();
        let SExpr::List(items) = text else {
            panic!("expected structured help")
        };
        let SExpr::List(all) = &help else {
            panic!("expected catalogue")
        };
        assert_eq!(items.len(), 5);
        assert!(all[4..].contains(&items[4]), "{topic}");
    }
    assert_eq!(m.check(&d, Some("review")), Ok(()));
    assert_eq!(outcome(&d, Case::BadSignature, false), "rejected");
}

#[test]
fn declarations_are_checked_fully_without_a_live_message() {
    let v: Value = serde_json::from_str(GOLDEN).unwrap();
    let policy = v["verifier"]["policy"].as_str().unwrap();
    let issuer = v["issuer"].as_str().unwrap();
    let wrong_codec = Multikey::new(PublicKeyCodec::X25519, &[1; 32])
        .unwrap()
        .to_multibase();
    for (form, error) in [
        (
            policy.replace(issuer, &format!("did:key:{wrong_codec}")),
            "Ed25519",
        ),
        (policy.replace(issuer, "did:key:invalid"), "Ed25519"),
        (policy.replace("2026-07-01T00:00:00Z", "today"), "RFC 3339"),
        (format!("{policy} (check)"), "verify"),
        (policy.replace("(verify ", "("), "verify"),
    ] {
        let d = with_policy("string", &form);
        let result = module().check(&d, Some("review"));
        assert!(
            matches!(result,Err(InspectionError::Diagnostic(ref e)) if e.contains(error)),
            "{form}: {result:?}"
        );
        assert_eq!(outcome(&d, Case::Good, false), "rejected");
    }
    let cast = with_policy("cast", policy);
    assert!(
        matches!(module().check(&cast,None),Err(InspectionError::Diagnostic(msg)) if msg.contains("act-scoped"))
    );
    let wrong = with_policy("integer", policy);
    assert!(
        matches!(module().check(&wrong,Some("review")),Err(InspectionError::Diagnostic(msg)) if msg.contains(":organisation"))
    );
    let open = with_policy("open", policy);
    assert_eq!(module().check(&open, Some("review")), Ok(()));
    assert_eq!(outcome(&open, Case::Good, false), "accepted");

    // With no declared shape the verifier must still check the signed data.
    let fixture = generate(&open, Case::Good, 2);
    let text = fixture["reviews"][0]["message"].as_str().unwrap();
    let root = ContentHash(fixture["root"]["address"].as_str().unwrap().into());
    let actor = SigningKey::from_bytes(&[2; 32]);
    for replacement in ["", ":organisation 42", r#":organisation "Melbourne""#] {
        let changed = text.replace(r#":organisation "Sydney""#, replacement);
        let mut item = signed(&changed, &actor);
        item["challenge"] = json!(statement(&open, &message(&changed), &root, Scope::Act).unwrap());
        assert!(
            matches!(
                replay(&open, &fixture, &item).unwrap(),
                AdmissionState::Rejected(CausalViolation::Witness { .. })
            ),
            "{replacement}"
        );
    }
}

#[test]
#[ignore = "requires lake build LeanCbcl.SameKey in lean-cbcl"]
fn same_key_matches_live_lean() {
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "SameKeyOracle.lean"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-cbcl"))
        .output()
        .expect("run Lean same-key model");
    let rows = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{rows}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let original = install(SOURCE);
    let mut counts = [0; 4];
    let mut seen = std::collections::BTreeSet::new();
    for row in rows.lines() {
        let cols = row.split('\t').collect::<Vec<_>>();
        assert!(
            seen.insert(row.rsplit_once('\t').unwrap().0),
            "duplicate {row}"
        );
        match cols[..] {
            ["describe", topic, expected] => {
                let count = match module().describe(&original, Some("review"), Some(topic)) {
                    Ok(SExpr::List(items)) => items.len() - 4,
                    Err(InspectionError::Diagnostic(_)) => 0,
                    other => panic!("{row}: {other:?}"),
                };
                assert_eq!(count.to_string(), expected, "{row}");
                counts[0] += 1;
            }
            ["check", shape, forms, expected] => {
                let d = with_policy(shape, forms);
                let result = module().check(&d, (shape != "cast").then_some("review"));
                assert!(
                    matches!(result, Ok(()) | Err(InspectionError::Diagnostic(_))),
                    "{row}: {result:?}"
                );
                assert_eq!(result.is_ok().to_string(), expected, "{row}: {result:?}");
                counts[1] += 1;
            }
            ["policy", forms, expected] => {
                let d = with_policy("string", forms);
                assert_eq!(outcome(&d, Case::Good, false), expected, "{row}");
                counts[2] += 1;
            }
            ["verify", date, scenario, other, expected] => {
                let case = match scenario {
                    "good" => Case::Good,
                    "issuer" => Case::WrongIssuer,
                    "signature" => Case::BadSignature,
                    "organisation" => Case::WrongOrg,
                    "expired" => Case::Expired,
                    "status" => Case::Revocable,
                    "unaccredited" => Case::Unaccredited,
                    _ => panic!("{row}"),
                };
                let d = install(&SOURCE.replace("2026-07-01T00:00:00Z", date));
                assert_eq!(outcome(&d, case, other.parse().unwrap()), expected, "{row}");
                counts[3] += 1;
            }
            _ => panic!("unexpected row {row}"),
        }
    }
    assert_eq!(counts, [9, 66, 11, 84]);
}
