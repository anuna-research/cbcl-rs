use super::*;
use cbcl_core::protocol::CausalViolation;
use common::{did, multikey, present, Case};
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

// Public test seeds. Keep the issuer, wallet and CBCL keys independent.
fn generate(case: Case, nominated: u8) -> Value {
    let editor_key = SigningKey::from_bytes(&[1; 32]);
    let actor = SigningKey::from_bytes(&[2; 32]);
    let holder = SigningKey::from_bytes(&[3; 32]);
    let editor = format!("@{}", multikey(&editor_key));
    let reviewer = format!("@{}", multikey(&actor));
    let bound = format!("@{}", multikey(&SigningKey::from_bytes(&[nominated; 32])));
    let d = journal();
    let pin = dialect_hash(&d);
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
        statement(&d, &message(&review(decision, "")), &anchor, Scope::Act).unwrap()
    };
    // Both presentations have valid issuer and holder signatures for the
    // same proposal. Only one VC names the reviewer as its CBCL actor.
    let mut proofs = json!({});
    let mut proof = |key: &str| {
        let (vc, vp) = present(key, "Sydney", &holder, &challenge("accept"), case);
        let pin = address(&SExpr::Atom(Atom::Str(vp.clone())));
        proofs[&pin] = json!({"vcJwt": vc, "vpJwt": vp});
        pin
    };
    let matching = proof(&reviewer);
    let other = proof(&editor);
    let vector = |name: &str, decision: &str, evidence: &str, expected: &str| {
        let attachment = format!(r#" :witness (({reviewer} :researcher (ref "{evidence}")))"#);
        let mut item = signed(&review(decision, &attachment), &actor);
        item["name"] = json!(name);
        item["challenge"] = json!(challenge(decision));
        item["evidence"] = json!(evidence);
        item["expected"] = json!(["Pending", expected]);
        item
    };
    json!({
        "dialect": pin, "editor": editor, "reviewer": bound,
        "issuer": did(&SigningKey::from_bytes(&[11; 32])), "holder": did(&holder),
        "root": root, "proofs": proofs,
        "reviews": [
            vector("original review", "accept", &matching, "Accepted"),
            vector("presentation replayed on a changed decision", "reject", &matching, "Rejected"),
            vector("credential names another actor", "accept", &other, "Rejected")
        ]
    })
}

#[test]
fn golden_vectors() {
    let mut generated = generate(Case::Good, 2);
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
        let (before, after) = replay(&v, case);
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
    for case in [Case::WrongHolder, Case::WrongIssuer, Case::BadSignature] {
        let v = generate(case, 2);
        assert!(matches!(
            replay(&v, &v["reviews"][0]).1,
            AdmissionState::Rejected(CausalViolation::Witness { .. })
        ));
    }
}

#[test]
fn even_a_fresh_proof_cannot_occupy_another_actors_role() {
    let v = generate(Case::Good, 4);
    assert!(matches!(
        replay(&v, &v["reviews"][0]).1,
        AdmissionState::Rejected(CausalViolation::RoleConformance { .. })
    ));
}

#[test]
fn transport_authenticates_the_cast_and_the_whole_review() {
    let v: Value = serde_json::from_str(GOLDEN).unwrap();
    let d = journal();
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
