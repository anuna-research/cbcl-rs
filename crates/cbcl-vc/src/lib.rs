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
    witness::{Check, Profiles, Verdict},
};
use chrono::DateTime;
use ed25519_dalek::{Signature, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize};

pub struct Researcher;
pub const PROFILE: &str = "w3c-researcher-jwt-v1";
pub const VC_CONTEXT: &str = "https://www.w3.org/ns/credentials/v2";
pub const RESEARCH_VOCAB: &str = "https://anuna.io/ns/cbcl/research/v1#";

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

impl Profiles for Researcher {
    fn verify(&self, request: &Check<'_>) -> Verdict {
        if request.profile != PROFILE {
            return Verdict::Unknown;
        }
        verify_researcher(request).unwrap_or(Verdict::Invalid)
    }
}

fn verify_researcher(c: &Check<'_>) -> Option<Verdict> {
    let [key, org] = c.parameters else {
        return None;
    };
    if !key.is_symbol("key") || !org.is_symbol("organisation") {
        return None;
    }
    let [SExpr::Atom(Atom::Symbol(key)), SExpr::Atom(Atom::Str(org))] = c.arguments else {
        return None;
    };
    let [SExpr::List(issuers), SExpr::List(at)] = c.options else {
        return None;
    };
    let [op, SExpr::Atom(Atom::Symbol(set))] = issuers.as_slice() else {
        return None;
    };
    let [when, SExpr::Atom(Atom::Str(date))] = at.as_slice() else {
        return None;
    };
    if key != c.subject || !op.is_symbol("issuers") || !when.is_symbol("at") {
        return None;
    }
    let SExpr::Atom(Atom::Str(jwt)) = c.evidence else {
        return None;
    };
    let (vp, holder) = signed::<Presentation>(jwt, "vp+jwt")?;
    let [envelope] = vp.credentials;
    if vp.context != [VC_CONTEXT]
        || vp.types != ["VerifiablePresentation"]
        || vp.holder != holder
        || vp.id != format!("urn:cbcl:witness:{}", c.statement)
        || envelope.context != [VC_CONTEXT]
        || envelope.kind != "EnvelopedVerifiableCredential"
    {
        return None;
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
        || subject.cbcl_key != *key
        || subject.organisation != *org
    {
        return None;
    }
    let instant = DateTime::parse_from_rfc3339(date).ok()?;
    let from = DateTime::parse_from_rfc3339(&vc.valid_from).ok()?;
    let until = DateTime::parse_from_rfc3339(&vc.valid_until).ok()?;
    if instant < from || instant >= until {
        return None;
    }
    Some(c.member(set, &Atom::Str(issuer)))
}
