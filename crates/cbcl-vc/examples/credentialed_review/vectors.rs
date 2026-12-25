use super::*;
use cbcl_core::protocol::CausalViolation;
use common::{did, issue, multikey, present, Case};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::json;

fn signed(text: &str, key: &SigningKey) -> Value {
    let msg = message(text);
    let bytes = canonical_encode(&SExpr::from(&msg));
    json!({
        "message": text, "address": wire_address(&msg),
        "signingInput": B64.encode(&bytes), "signature": B64.encode(key.sign(&bytes).to_bytes())
    })
}

// Public test seeds. The credential subject and act signer share one key.
fn generate(d: &Dialect, case: Case, nominated: u8) -> Value {
    let editor_key = SigningKey::from_bytes(&[1; 32]);
    let actor = SigningKey::from_bytes(&[2; 32]);
    let editor = format!("@{}", multikey(&editor_key));
    let reviewer = format!("@{}", multikey(&actor));
    let bound = format!("@{}", multikey(&SigningKey::from_bytes(&[nominated; 32])));
    let pin = dialect_hash(d);
    let root = signed(
        &format!(
            r#"(with-roles ((editor {editor}) (reviewer {bound})) :dialect "{pin}" (signed {editor} (hello :thread "paper-42" :caused-by begin)))"#
        ),
        &editor_key,
    );
    let anchor = ContentHash(root["address"].as_str().unwrap().into());
    let review = |decision: &str, attachment: &str| {
        format!(
            r#"(signed {reviewer} (lang journal (review {editor} "{decision}" :organisation "Sydney" :thread "paper-42" :caused-by "{}"{attachment})))"#,
            anchor.0
        )
    };
    let challenge = |decision: &str| {
        statement(d, &message(&review(decision, "")), &anchor, Scope::Act).unwrap()
    };
    // This profile uses the raw issuer-signed credential as the evidence.
    let mut credentials = json!({});
    let mut proof = |subject: &SigningKey| {
        let vc = issue(subject, "Sydney", None, case);
        let pin = address(&SExpr::Atom(Atom::Str(vc.clone())));
        credentials[&pin] = json!(vc);
        pin
    };
    let matching = proof(&actor);
    let other = proof(&editor_key);
    let vector = |name: &str, decision: &str, evidence: &str, expected: &str| {
        let attachment = format!(r#" :witness (({reviewer} :researcher (ref "{evidence}")))"#);
        let mut item = signed(&review(decision, &attachment), &actor);
        item["name"] = json!(name);
        item["challenge"] = json!(challenge(decision));
        item["evidence"] = json!(evidence);
        item["expected"] = json!(["Pending", expected]);
        item
    };
    let original = vector("original review", "accept", &matching, "Accepted");
    let changed = vector(
        "fresh signature on a changed decision",
        "reject",
        &matching,
        "Accepted",
    );
    let mut tampered = changed.clone();
    tampered["name"] = json!("changed decision with the old signature");
    tampered["signature"] = original["signature"].clone();
    tampered["expected"] = json!(["AuthenticationFailed"]);
    json!({
        "dialect": pin, "editor": editor, "reviewer": bound,
        "issuer": did(&SigningKey::from_bytes(&[11; 32])), "subject": did(&actor),
        "root": root, "credentials": credentials,
        "reviews": [
            original, changed, tampered,
            vector("credential names another actor", "accept", &other, "Rejected")
        ]
    })
}

#[test]
fn golden_vectors() {
    let d = install(SOURCE);
    let mut generated = generate(&d, Case::Good, 2);
    generated.sort_all_objects();
    if std::env::var_os("CBCL_WRITE_REVIEW_VECTOR").is_some() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/vectors/credentialed-review.json"
        );
        std::fs::write(
            path,
            serde_json::to_string_pretty(&generated).unwrap() + "\n",
        )
        .unwrap();
        return;
    }
    let v: Value = serde_json::from_str(GOLDEN).unwrap();
    assert_eq!(generated, v);
    for case in v["reviews"].as_array().unwrap() {
        let (before, after) = match replay(&d, &v, case) {
            Err(AdmissionError::Authentication(_)) => {
                assert_eq!(case["expected"], json!(["AuthenticationFailed"]));
                continue;
            }
            result => result.unwrap(),
        };
        assert_eq!(before, AdmissionState::Pending);
        let outcome = match after {
            AdmissionState::Accepted => "Accepted",
            AdmissionState::Rejected(CausalViolation::Witness { .. }) => "Rejected",
            other => panic!("unexpected review outcome {other:?}"),
        };
        assert_eq!(case["expected"], json!(["Pending", outcome]));
    }
}

#[test]
fn valid_envelope_does_not_repair_invalid_evidence() {
    let d = install(SOURCE);
    for case in [
        Case::WrongIssuer,
        Case::BadSignature,
        Case::WrongOrg,
        Case::Expired,
        Case::Revocable,
        Case::Unaccredited,
    ] {
        let v = generate(&d, case, 2);
        assert!(matches!(
            replay(&d, &v, &v["reviews"][0]).unwrap().1,
            AdmissionState::Rejected(CausalViolation::Witness { .. })
        ));
    }
}

#[test]
fn even_a_fresh_proof_cannot_occupy_another_actors_role() {
    let d = install(SOURCE);
    let v = generate(&d, Case::Good, 4);
    assert!(matches!(
        replay(&d, &v, &v["reviews"][0]).unwrap().1,
        AdmissionState::Rejected(CausalViolation::RoleConformance { .. })
    ));
}

#[test]
fn transport_authenticates_the_cast_and_the_whole_review() {
    let v: Value = serde_json::from_str(GOLDEN).unwrap();
    let d = install(SOURCE);
    let case = &v["reviews"][0];
    let gate = transport(&d, &v, case);
    let actor = v["reviewer"].as_str().unwrap();
    let other = v["editor"].as_str().unwrap();
    let cast = v["root"]["message"].as_str().unwrap();
    let act = case["message"].as_str().unwrap();
    // Reuse the detached signatures after changing the nominated reviewer,
    // the act signer, or the signed decision.
    for text in [
        cast.replace(actor, other),
        act.replacen(actor, other, 1),
        act.replace("accept", "reject"),
    ] {
        assert!(gate.authenticate(&message(&text)).is_err());
    }
}

// Replace only the witness attachment. The proposal challenge stays constant,
// but the actor must sign the new evidence address.
fn attach(v: &mut Value, owner: &str, token: String) -> Value {
    let pin = address(&SExpr::Atom(Atom::Str(token.clone())));
    v["credentials"][&pin] = json!(token);
    let original = &v["reviews"][0];
    let wire = original["message"]
        .as_str()
        .unwrap()
        .replace(original["evidence"].as_str().unwrap(), &pin)
        .replace(
            &format!("({} :researcher", v["reviewer"].as_str().unwrap()),
            &format!("({owner} :researcher"),
        );
    let mut case = signed(&wire, &SigningKey::from_bytes(&[2; 32]));
    case["challenge"] = original["challenge"].clone();
    case["evidence"] = json!(pin);
    case
}

#[test]
fn legacy_claims_and_presentations_are_not_same_key_credentials() {
    let d = install(SOURCE);
    let mut v = generate(&d, Case::Good, 2);
    let actor = SigningKey::from_bytes(&[2; 32]);
    let key = format!("@{}", multikey(&actor));
    let (legacy, presentation) = present(
        &key,
        "Sydney",
        &actor,
        v["reviews"][0]["challenge"].as_str().unwrap(),
        Case::Good,
    );
    for token in [legacy, presentation] {
        let case = attach(&mut v, &key, token);
        assert!(matches!(
            replay(&d, &v, &case).unwrap(),
            (
                AdmissionState::Pending,
                AdmissionState::Rejected(CausalViolation::Witness { .. })
            )
        ));
    }
}

#[test]
fn a_quantified_participant_cannot_replace_the_act_signer() {
    for (role, seed) in [("reviewer", 2), ("editor", 1)] {
        let d = install(&SOURCE.replace(
            "(researcher (context act signer) :organisation)",
            &format!("(every p (role {role}) (researcher (key p) :organisation))"),
        ));
        let mut v = generate(&d, Case::Good, 2);
        let key = SigningKey::from_bytes(&[seed; 32]);
        let case = attach(
            &mut v,
            &format!("@{}", multikey(&key)),
            issue(&key, "Sydney", None, Case::Good),
        );
        let (before, after) = replay(&d, &v, &case).unwrap();
        assert_eq!(before, AdmissionState::Pending);
        if role == "reviewer" {
            assert_eq!(after, AdmissionState::Accepted);
        } else {
            // The argument, evidence row and VC all name the editor. Only the
            // independently supplied act signer identifies the reviewer.
            assert!(matches!(
                after,
                AdmissionState::Rejected(CausalViolation::Witness { .. })
            ));
        }
    }
}

#[test]
fn act_only_profile_rejects_cast_obligations() {
    let d = install(&SOURCE.replace("witness review", "witness cast").replace(
        "(context act signer) :organisation",
        "(context act signer) \"Sydney\"",
    ));
    assert!(cbcl_witness::validate_with_profiles(&d, &Researcher).is_err());
}
