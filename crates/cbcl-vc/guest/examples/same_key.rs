//! One issuer-signed credential. The host authenticates the entire act under
//! the same Ed25519 key as the credential subject before running this check.
#![forbid(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    multikey::{Multikey, PublicKeyCodec},
    sexpr::{Atom, SExpr},
};
use cbcl_witness_wasm::{
    abi::{Input, Request, SignedRequest},
    Scope, Verdict,
};
use chrono::DateTime;
use ed25519_dalek::{Signature, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize};

include!("../../src/schema.rs");
cbcl_witness_wasm::witness_adapter!(v2, run, report);

include!("../src/jose.rs");

include!("../src/credential.rs");

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Subject {
    id: String,
    organisation: String,
    accredited: bool,
}

pub fn run(input: SignedRequest) -> Verdict {
    let request = input.request;
    check(&request, input.signer.as_deref()).unwrap_or_else(|| {
        report(if request.call.is_some() { 2 } else { 1 });
        Verdict::Invalid
    })
}

fn check(request: &Request, signer: Option<&str>) -> Option<Verdict> {
    let SExpr::List(parameters) = &request.goal else {
        return None;
    };
    let [key, org] = parameters.as_slice() else {
        return None;
    };
    if request.name != SAME_KEY_PROFILE
        || request.scope != Scope::Act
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
    // The innermost participant and the dialect argument are not authority.
    // Both must refer to the signer supplied independently by the host.
    if key != &c.subject || key != signer? {
        report(3);
        return Some(Verdict::Invalid);
    }
    let SExpr::Atom(Atom::Str(jwt)) = c.evidence.as_ref()? else {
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
