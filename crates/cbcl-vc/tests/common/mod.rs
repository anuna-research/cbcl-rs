//! Deterministic, publicly known signing keys for the VC test fixtures only.
use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::multikey::{Multikey, PublicKeyCodec};
use cbcl_vc::{RESEARCH_VOCAB, VC_CONTEXT};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};

pub fn multikey(key: &SigningKey) -> String {
    Multikey::new(PublicKeyCodec::Ed25519, key.verifying_key().as_bytes())
        .unwrap()
        .to_multibase()
}
pub fn did(key: &SigningKey) -> String {
    format!("did:key:{}", multikey(key))
}
fn token(key: &SigningKey, typ: &str, mut value: Value) -> String {
    let mut header = json!({"alg":"EdDSA","typ":typ,"kid":format!("{}#{}",did(key),multikey(key))});
    // The workspace also enables serde_json/preserve_order. Keep the signed
    // fixture bytes identical with either feature set.
    header.sort_all_objects();
    value.sort_all_objects();
    let input = format!(
        "{}.{}",
        B64.encode(header.to_string()),
        B64.encode(value.to_string())
    );
    format!(
        "{input}.{}",
        B64.encode(key.sign(input.as_bytes()).to_bytes())
    )
}

#[derive(Clone, Copy, PartialEq)]
pub enum Case {
    Good,
    WrongIssuer,
    WrongHolder,
    BadSignature,
    WrongStatement,
    WrongKey,
    WrongOrg,
    Expired,
    Revocable,
    Unaccredited,
}

pub fn issue(holder: &SigningKey, org: &str, actor: Option<&str>, case: Case) -> String {
    let issuer = SigningKey::from_bytes(&[if case == Case::WrongIssuer { 99 } else { 11 }; 32]);
    let mut credential = json!({
        "@context":[VC_CONTEXT,{"@vocab":RESEARCH_VOCAB}],
        "type":["VerifiableCredential","ResearcherCredential"],"issuer":did(&issuer),
        "validFrom":"2026-01-01T00:00:00Z",
        "validUntil":if case==Case::Expired{"2026-07-01T00:00:00Z"}else{"2027-01-01T00:00:00Z"},
        "credentialSubject":{
            "id":did(holder),
            "organisation":if case==Case::WrongOrg{"Unlisted"}else{org},
            "accredited":case!=Case::Unaccredited,
        }
    });
    if let Some(key) = actor {
        credential["credentialSubject"]["cbclKey"] = json!(if case == Case::WrongKey {
            "@other"
        } else {
            key
        });
    }
    if case == Case::Revocable {
        credential["credentialStatus"] = json!({"type":"UnknownStatus"});
    }
    let mut vc = token(&issuer, "vc+jwt", credential);
    if case == Case::BadSignature {
        let i = vc.rfind('.').unwrap() + 1;
        let replace = if vc.as_bytes()[i] == b'a' { "b" } else { "a" };
        vc.replace_range(i..i + 1, replace);
    }
    vc
}

pub fn present(
    who: &str,
    org: &str,
    holder: &SigningKey,
    challenge: &str,
    case: Case,
) -> (String, String) {
    let vc = issue(holder, org, Some(who), case);
    let other = SigningKey::from_bytes(&[88; 32]);
    let signer = if case == Case::WrongHolder {
        &other
    } else {
        holder
    };
    let challenge = if case == Case::WrongStatement {
        "another-thread"
    } else {
        challenge
    };
    let vp = token(
        signer,
        "vp+jwt",
        json!({
            "@context":[VC_CONTEXT],"type":["VerifiablePresentation"],
            "id":format!("urn:cbcl:witness:{challenge}"),"holder":did(signer),
            "verifiableCredential":[{
                "@context":[VC_CONTEXT],"type":"EnvelopedVerifiableCredential",
                "id":format!("data:application/vc+jwt,{vc}")
            }]
        }),
    );
    (vc, vp)
}
