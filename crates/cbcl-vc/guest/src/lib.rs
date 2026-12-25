//! Fixed, offline W3C VC 2.0 JOSE profile for the peer review example.
//!
//! Each proof is a single compact vp+jwt with one enveloped vc+jwt.
//! Both keys are Ed25519 did:key identifiers. The holder and issuer are
//! independent. The signed dialect supplies the accepted issuer set and
//! historical eligibility instant. No implicit network or wall clock.
#![forbid(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    multikey::{Multikey, PublicKeyCodec},
    sexpr::{Atom, SExpr},
};
use cbcl_witness_wasm::{
    abi::{Input, Request},
    Verdict,
};
use chrono::DateTime;
use ed25519_dalek::{Signature, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize};

include!("../../src/schema.rs");
cbcl_witness_wasm::witness_adapter!(run, report);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    alg: String,
    typ: String,
    kid: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Presentation {
    #[serde(rename = "@context")]
    context: [String; 1],
    #[serde(rename = "type")]
    types: [String; 1],
    id: String,
    holder: String,
    #[serde(rename = "verifiableCredential")]
    credentials: [Envelope; 1],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    #[serde(rename = "@context")]
    context: [String; 1],
    #[serde(rename = "type")]
    kind: String,
    id: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Extension {
    #[serde(rename = "@vocab")]
    vocab: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Credential {
    #[serde(rename = "@context")]
    context: (String, Extension),
    #[serde(rename = "type")]
    types: [String; 2],
    issuer: String,
    valid_from: String,
    valid_until: String,
    credential_subject: Subject,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Subject {
    id: String,
    organisation: String,
    cbcl_key: String,
    accredited: bool,
}

// Decode a closed schema (including rejection of duplicate members) and
// verify the original signing input. Never use a token-selected algorithm,
// dereference a key URL or accept unsigned JSON.
fn signed<T: DeserializeOwned>(token: &str, typ: &str) -> Option<(T, String)> {
    if token.len() > 32768 {
        return None;
    }
    let (input, sig) = token.rsplit_once('.')?;
    let (header, payload) = input.split_once('.')?;
    let bytes = B64.decode(header).ok()?;
    if bytes.first() != Some(&b'{') {
        return None;
    }
    let header: Header = serde_json::from_slice(&bytes).ok()?;
    if header.alg != "EdDSA" || header.typ != typ {
        return None;
    }
    let (did, fragment) = header.kid.split_once('#')?;
    let key = did.strip_prefix("did:key:")?;
    if key != fragment {
        return None;
    }
    let public = Multikey::parse(key).ok()?;
    if public.codec() != PublicKeyCodec::Ed25519 || public.to_multibase() != key {
        return None;
    }
    let verifier = VerifyingKey::from_bytes(public.public_key_bytes().try_into().ok()?).ok()?;
    let signature = Signature::from_slice(&B64.decode(sig).ok()?).ok()?;
    verifier.verify_strict(input.as_bytes(), &signature).ok()?;
    let json = B64.decode(payload).ok()?;
    if json.first() != Some(&b'{') {
        return None;
    }
    Some((serde_json::from_slice(&json).ok()?, did.to_owned()))
}

pub fn run(request: Request) -> Verdict {
    check(&request).unwrap_or_else(|| {
        report(if request.call.is_some() { 2 } else { 1 });
        Verdict::Invalid
    })
}

fn check(request: &Request) -> Option<Verdict> {
    let SExpr::List(parameters) = &request.goal else {
        return None;
    };
    let [key, org] = parameters.as_slice() else {
        return None;
    };
    if request.name != PROFILE
        || request.input_names != ["issuers"]
        || !key.is_symbol("key")
        || !org.is_symbol("organisation")
    {
        return None;
    }
    let [SExpr::List(at)] = request.declarations.as_slice() else {
        return None;
    };
    let [when, SExpr::Atom(Atom::Str(date))] = at.as_slice() else {
        return None;
    };
    if !when.is_symbol("at") {
        return None;
    }
    let instant = DateTime::parse_from_rfc3339(date).ok()?;
    let Some(c) = &request.call else {
        return Some(Verdict::Valid);
    };
    let SExpr::Atom(Atom::Symbol(key)) = c.bindings.get("key")? else {
        return None;
    };
    let SExpr::Atom(Atom::Str(org)) = c.bindings.get("organisation")? else {
        return None;
    };
    if key != &c.subject {
        return None;
    }
    let SExpr::Atom(Atom::Str(jwt)) = c.evidence.as_ref()? else {
        return None;
    };
    let (vp, holder) = signed::<Presentation>(jwt, "vp+jwt")?;
    let [envelope] = vp.credentials;
    if vp.context != [VC_CONTEXT]
        || vp.types != ["VerifiablePresentation"]
        || vp.holder != holder
        || envelope.context != [VC_CONTEXT]
        || envelope.kind != "EnvelopedVerifiableCredential"
    {
        return None;
    }
    if vp.id != format!("urn:cbcl:witness:{}", c.statement) {
        report(3);
        return Some(Verdict::Invalid);
    }
    let token = envelope.id.strip_prefix("data:application/vc+jwt,")?;
    let (vc, issuer) = signed::<Credential>(token, "vc+jwt")?;
    let subject = vc.credential_subject;
    if vc.context.0 != VC_CONTEXT
        || vc.context.1.vocab != RESEARCH_VOCAB
        || vc.types != ["VerifiableCredential", "ResearcherCredential"]
        || vc.issuer != issuer
        || subject.id != holder
        || !subject.accredited
    {
        return None;
    }
    if subject.cbcl_key != *key || subject.organisation != *org {
        report(4);
        return Some(Verdict::Invalid);
    }
    let from = DateTime::parse_from_rfc3339(&vc.valid_from).ok()?;
    let until = DateTime::parse_from_rfc3339(&vc.valid_until).ok()?;
    if instant < from || instant >= until {
        report(5);
        return Some(Verdict::Invalid);
    }
    let trusted = match c.inputs.get("issuers")? {
        Input::Literal(atoms) => atoms.contains(&Atom::Str(issuer)),
        Input::Snapshot(cbcl_core::state::ScalarType::Str, values) => {
            values.contains(&cbcl_core::state::Value::Str(issuer))
        }
        _ => false,
    };
    if !trusted {
        report(6);
    }
    Some(Verdict::check(trusted))
}
