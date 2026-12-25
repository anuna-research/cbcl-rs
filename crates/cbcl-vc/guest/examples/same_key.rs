//! One issuer-signed credential. The host authenticates the entire act under
//! the same Ed25519 key as the credential subject before running this check.
#![forbid(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    multikey::{Multikey, PublicKeyCodec},
    sexpr::{Atom, SExpr},
};
use cbcl_witness_wasm::{abi::Request, Scope, Verdict};
use chrono::DateTime;
use ed25519_dalek::{Signature, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize};

include!("../../src/schema.rs");
cbcl_witness_wasm::witness_adapter!(run, report);

include!("../src/jose.rs");

include!("../src/credential.rs");

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Subject {
    id: String,
    organisation: String,
    accredited: bool,
}

pub fn run(request: Request) -> Verdict {
    check(&request).unwrap_or_else(|| {
        report(2);
        Verdict::Invalid
    })
}

fn check(c: &Request) -> Option<Verdict> {
    let [issuer, at] = c.policy.as_slice() else {
        return None;
    };
    let (trusted_issuer, instant) = policy(issuer, at)?;
    if c.name != SAME_KEY_PROFILE || c.scope != Scope::Act {
        report(1);
        return Some(Verdict::Invalid);
    }
    let fields = cbcl_core::state::keyword_fields(&c.simple);
    let SExpr::Atom(Atom::Str(org)) = fields.get("organisation")? else {
        return None;
    };
    let key = &c.signer;
    let SExpr::Atom(Atom::Str(jwt)) = &c.evidence else {
        return None;
    };
    let (vc, issuer) = signed::<Credential>(jwt, "vc+jwt")?;
    let subject = vc.credential_subject;
    if vc.context.0 != VC_CONTEXT
        || vc.context.1.vocab != RESEARCH_VOCAB
        || vc.types != ["VerifiableCredential", "ResearcherCredential"]
        || vc.issuer != issuer
        || !subject.accredited
    {
        return None;
    }
    let multibase = key.strip_prefix('@')?;
    let public = Multikey::parse(multibase).ok()?;
    if public.codec() != PublicKeyCodec::Ed25519
        || public.to_multibase() != multibase
        || subject.id != format!("did:key:{multibase}")
        || subject.organisation != *org
    {
        report(4);
        return Some(Verdict::Invalid);
    }
    let from = DateTime::parse_from_rfc3339(&vc.valid_from).ok()?;
    let until = DateTime::parse_from_rfc3339(&vc.valid_until).ok()?;
    if instant < from || instant >= until {
        report(5);
        return Some(Verdict::Invalid);
    }
    let trusted = issuer == trusted_issuer;
    if !trusted {
        report(6);
    }
    Some(Verdict::check(trusted))
}
