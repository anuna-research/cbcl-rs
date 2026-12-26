use super::*;
use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::store::ContentHash;
use cbcl_core::{
    admission::AdmissionGate, canonical::canonical_encode, protocol::CausalViolation,
    state::wire_address,
};
use common::{did, issue, multikey, present, Case};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::json;

#[path = "entries.rs"]
mod entries;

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
    let matching = issue(&actor, "Sydney", None, case);
    let other = issue(&editor_key, "Sydney", None, case);
    let vector = |name: &str, decision: &str, evidence: &str, expected: &str| {
        let attachment = format!(r#" :witness "{evidence}""#);
        let mut item = signed(&review(decision, &attachment), &actor);
        item["name"] = json!(name);
        item["challenge"] = json!(challenge(decision));
        item["expected"] = json!(expected);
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
    tampered["expected"] = json!("AuthenticationFailed");
    json!({
        "dialect": pin, "editor": editor, "reviewer": bound,
        "issuer": did(&SigningKey::from_bytes(&[11; 32])), "subject": did(&actor),
        "root": root,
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
    let obligation = cbcl_core::witness::obligations(&d).unwrap()[&Some("review")]
        .leaves()
        .next()
        .unwrap();
    assert_eq!(obligation.language, SAME_KEY_PROFILE);
    assert_eq!(obligation.pin, module().semantics());
    let [call] = obligation.policy else {
        panic!("expected exactly one verify call")
    };
    let describe = format!("(lang {SAME_KEY_PROFILE} (describe verify))");
    let check = format!("(lang {SAME_KEY_PROFILE} (check))");
    let ok = inspect(&d, &check).unwrap().to_string();
    assert_eq!(ok, "(ok)");
    generated["verifier"] = json!({
        "language": obligation.language,
        "pin": obligation.pin,
        "policy": call.to_string(),
        "describe": {"request": describe, "reply": inspect(&d, &describe).unwrap().to_string()},
        "check": {"request": check, "reply": ok}
    });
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
        let after = match replay(&d, &v, case) {
            Err(AdmissionError::Authentication(_)) => {
                assert_eq!(case["expected"], json!("AuthenticationFailed"));
                continue;
            }
            result => result.unwrap(),
        };
        let outcome = match after {
            AdmissionState::Accepted => "Accepted",
            AdmissionState::Rejected(CausalViolation::Witness { .. }) => "Rejected",
            other => panic!("unexpected review outcome {other:?}"),
        };
        assert_eq!(case["expected"], json!(outcome));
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
            replay(&d, &v, &v["reviews"][0]).unwrap(),
            AdmissionState::Rejected(CausalViolation::Witness { .. })
        ));
    }
}

#[test]
fn even_a_fresh_proof_cannot_occupy_another_actors_role() {
    let d = install(SOURCE);
    let v = generate(&d, Case::Good, 4);
    assert!(matches!(
        replay(&d, &v, &v["reviews"][0]).unwrap(),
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

#[test]
fn legacy_claims_and_presentations_are_not_same_key_credentials() {
    let d = install(SOURCE);
    let v = generate(&d, Case::Good, 2);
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
        let original = &v["reviews"][0];
        let text = original["message"].as_str().unwrap();
        let (prefix, rest) = text.split_once(":witness \"").unwrap();
        let (_, end) = rest.split_once('"').unwrap();
        let mut case = signed(&format!("{prefix}:witness \"{token}\"{end}"), &actor);
        case["challenge"] = original["challenge"].clone();
        assert!(matches!(
            replay(&d, &v, &case).unwrap(),
            AdmissionState::Rejected(CausalViolation::Witness { .. })
        ));
    }
}

#[test]
fn composed_review_routes_two_languages_and_either_issuer() {
    use cbcl_witness_wasm::Modules;
    let source = include_str!("../composed-review.cbcl");
    let d = install(source);
    let panel = cbcl_spindle::module();
    let vc = module();
    let target = Some("review");
    let packages = [panel, vc];
    for package in packages {
        package.check(&d, target).unwrap();
    }
    // Inspection must check even a repeated pin's second policy.
    let second = did(&SigningKey::from_bytes(&[99; 32]));
    assert!(source.contains(&second));
    let malformed = install(&source.replace(&second, "not-a-key"));
    assert!(matches!(
        vc.check(&malformed, target),
        Err(InspectionError::Diagnostic(_))
    ));
    assert!(inspect(&malformed, &format!("(lang {SAME_KEY_PROFILE} (check))")).is_err());

    let actor = SigningKey::from_bytes(&[2; 32]);
    let first = issue(&actor, "Sydney", None, Case::Good);
    // The second key is untrusted in the single-issuer example.
    let other = issue(&actor, "Sydney", None, Case::WrongIssuer);
    let v = generate(&d, Case::Good, 2);
    let original = &v["reviews"][0];
    let attach = |data: &str| {
        let text = original["message"]
            .as_str()
            .unwrap()
            .replace(&format!("\"{first}\""), data);
        let mut act = signed(&text, &actor);
        act["challenge"] = original["challenge"].clone();
        act
    };
    let left = attach(&format!(r#"(() ("{first}" ()))"#));
    let right = attach(&format!(r#"(() (() "{other}"))"#));
    // A second participant installs the dialect independently and loads the
    // packages in reverse order alongside an unrelated credential verifier.
    let peer = install(source);
    let peer_vc = LanguageModule::new(include_bytes!("../../src/same_key.wasm")).unwrap();
    let extra = Researcher::module(cbcl_vc::PROFILE).unwrap();
    let agree = |item: &Value| {
        let result = replay_with(&d, &v, item, Modules(&packages)).unwrap();
        let other = replay_with(&peer, &v, item, Modules(&[extra, &peer_vc, panel])).unwrap();
        assert_eq!(result, other);
        result
    };
    for item in [&left, &right] {
        assert_eq!(
            replay_with(&d, &v, item, cbcl_core::witness::Unavailable).unwrap(),
            AdmissionState::Pending
        );
        for missing in [panel, vc] {
            assert_eq!(
                replay_with(&d, &v, item, missing).unwrap(),
                AdmissionState::Pending
            );
        }
        assert_eq!(agree(item), AdmissionState::Accepted);
    }
    let mut changed = right.clone();
    changed["signature"] = left["signature"].clone();
    assert!(matches!(
        replay_with(&d, &v, &changed, Modules(&packages)),
        Err(AdmissionError::Authentication(_))
    ));
    for data in [
        format!(r#"(() ("{other}" "{first}"))"#), // credentials under the wrong issuers
        format!(r#"(extra ("{first}" ()))"#),     // Spindle accepts only ()
        format!(r#"(() ("{first}"))"#),           // omitted sibling slot
    ] {
        assert!(matches!(
            agree(&attach(&data)),
            AdmissionState::Rejected(CausalViolation::Witness { .. })
        ));
    }
}

#[test]
fn dialect_hash_commits_to_each_pin_and_its_arguments() {
    use cbcl_core::canonical::dialect_name;
    let source = include_str!("../composed-review.cbcl");
    let first = did(&SigningKey::from_bytes(&[11; 32]));
    let second = did(&SigningKey::from_bytes(&[99; 32]));
    let d = install(source);
    let changed = install(&source.replace(&second, &first));
    let pin = module().semantics();
    let pins = |dialect: &Dialect| {
        cbcl_core::witness::obligations(dialect).unwrap()[&Some("review")]
            .leaves()
            .map(|leaf| leaf.pin.to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(pins(&d), [cbcl_spindle::module().semantics(), pin, pin]);
    assert_eq!(pins(&d), pins(&changed));
    assert_ne!(dialect_hash(&d), dialect_hash(&changed));
    assert_ne!(dialect_name(&d), dialect_name(&changed));
    assert_eq!(
        dialect_name(&d),
        cbcl_parser::state_exports::dialect_hash_str(source).unwrap()
    );
    for hash in [pin, &dialect_hash(&d), &dialect_name(&d)] {
        assert!(cbcl_core::multihash::decode(hash).is_some());
    }
    let end = source.rfind(pin).unwrap();
    let mut repinned = source.to_string();
    repinned.replace_range(end..end + pin.len(), cbcl_spindle::module().semantics());
    let repinned = install(&repinned);
    assert_ne!(dialect_hash(&d), dialect_hash(&repinned));
    assert_ne!(dialect_name(&d), dialect_name(&repinned));
}
