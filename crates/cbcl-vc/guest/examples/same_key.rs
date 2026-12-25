//! One issuer-signed credential. The host authenticates the entire act under
//! the same Ed25519 key as the credential subject before running this check.
#![forbid(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    multikey::{Multikey, PublicKeyCodec},
    sexpr::{Atom, SExpr},
    shape::TypeConstraint,
};
use cbcl_witness_wasm::{
    abi::Request,
    inspection::{CheckContext, DescribeContext, Description},
    Scope, Verdict,
};
use chrono::DateTime;
use ed25519_dalek::{Signature, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize};

include!("../../src/schema.rs");
cbcl_witness_wasm::witness_adapter!(verify, report);
cbcl_witness_wasm::inspection_adapter!(describe, check);

include!("../src/jose.rs");

include!("../src/credential.rs");

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Subject {
    id: String,
    organisation: String,
    accredited: bool,
}

const TOPICS: &[(&str, &str)] = &[
    ("describe", "(describe) lists topics. (describe topic) explains one topic."),
    ("check", "(check) checks the act target, policy and declared :organisation type. It receives no credential or signer."),
    ("verify", "(verify (issuer \"did:key:...\") (at \"...\")) requires an issuer-signed ResearcherCredential with accredited true, matching subject and organisation, and eligibility at the fixed instant."),
    ("issuer", "The single trusted issuer must be a canonical Ed25519 did:key. Its key must sign the VC and its DID must match the issuer claim."),
    ("at", "Use an RFC 3339 instant. validFrom is inclusive and validUntil is exclusive. No wall clock or online revocation lookup is used."),
    ("organisation", "The act must have a string :organisation equal to credentialSubject.organisation."),
    ("signer", "The authenticated act signer @<multibase> must match credentialSubject.id did:key:<multibase>. The act signature proves possession. No separate presentation is accepted."),
    ("witness", "Attach one compact vc+jwt string as :witness. This closed profile accepts EdDSA with Ed25519 and rejects additional claims, including cbclKey and credentialStatus."),
];

pub fn describe(ctx: &DescribeContext, topic: Option<&str>) -> Result<Description, String> {
    if ctx.name != SAME_KEY_PROFILE {
        return Err("expected lang w3c-researcher-same-key-v1".into());
    }
    let entries: Description = TOPICS
        .iter()
        .filter(|(name, _)| topic.is_none_or(|t| t == *name))
        .map(|&(name, text)| (name.into(), text.into()))
        .collect();
    if entries.is_empty() {
        return Err(format!(
            "unknown same-key topic {}",
            topic.unwrap_or_default()
        ));
    }
    Ok(entries)
}

// The inspector and the verifier parse the entire signed policy independently.
fn parse_policy<'a>(
    language: &str,
    scope: Scope,
    forms: &'a [SExpr],
) -> Result<(&'a str, DateTime<chrono::FixedOffset>), &'static str> {
    if language != SAME_KEY_PROFILE || scope != Scope::Act {
        return Err("expected an act-scoped w3c-researcher-same-key-v1 declaration");
    }
    const SYNTAX: &str = "expected (verify (issuer \"did:key:...\") (at \"RFC 3339 instant\"))";
    let [SExpr::List(call)] = forms else {
        return Err(SYNTAX);
    };
    let [op, issuer, at] = call.as_slice() else {
        return Err(SYNTAX);
    };
    if !op.is_symbol("verify") {
        return Err(SYNTAX);
    }
    let (did, instant) = policy(issuer, at).ok_or(SYNTAX)?;
    const KEY: &str = "issuer must be a canonical Ed25519 did:key";
    let key = did.strip_prefix("did:key:").ok_or(KEY)?;
    let public = Multikey::parse(key).map_err(|_| KEY)?;
    if public.codec() != PublicKeyCodec::Ed25519 || public.to_multibase() != key {
        return Err(KEY);
    }
    VerifyingKey::from_bytes(public.public_key_bytes().try_into().map_err(|_| KEY)?)
        .map_err(|_| KEY)?;
    Ok((did, instant))
}

pub fn check(ctx: &CheckContext, forms: &[SExpr]) -> Result<(), String> {
    let scope = if ctx.target.is_some() {
        Scope::Act
    } else {
        Scope::Cast
    };
    parse_policy(&ctx.language.name, scope, forms)?;
    for (name, ty) in &ctx.fields {
        if name == "organisation" && !matches!(ty, TypeConstraint::String | TypeConstraint::Hlc) {
            return Err(format!(":organisation must be a string, found {ty}"));
        }
    }
    Ok(())
}

pub fn verify(request: Request) -> Verdict {
    let Ok((issuer, instant)) = parse_policy(&request.name, request.scope, &request.policy) else {
        report(1);
        return Verdict::Invalid;
    };
    credential(&request, issuer, instant).unwrap_or_else(|| {
        report(2);
        Verdict::Invalid
    })
}

fn credential(
    c: &Request,
    trusted_issuer: &str,
    instant: DateTime<chrono::FixedOffset>,
) -> Option<Verdict> {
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
