//! Fixed, offline W3C VC 2.0 JOSE profile for the peer review example.
//!
//! Each proof is a single compact vp+jwt with one enveloped vc+jwt.
//! Both keys are Ed25519 did:key identifiers. The holder and issuer are
//! independent. The signed dialect supplies the trusted issuer and
//! historical eligibility instant. No implicit network or wall clock.
#![forbid(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD as B64, Engine};
use cbcl_core::{
    multikey::{Multikey, PublicKeyCodec},
    sexpr::{Atom, SExpr},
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

include!("jose.rs");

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

include!("credential.rs");

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Subject {
    id: String,
    organisation: String,
    cbcl_key: String,
    accredited: bool,
}

const TOPICS: &[(&str, &str)] = &[
    ("describe", "(describe) lists topics. (describe topic) explains one topic. The host supplies DescribeContext with the language name and pin."),
    ("context", "The host supplies context. describe receives the language and pin. check receives the cast target, dialect and policy. verify receives a Request with the policy, authenticated signer, witness-free act, sealed cast, nomination challenge and evidence."),
    ("check", "(check) receives CheckContext and the signed policy. It checks cast scope, the verify call, issuer, time and university list before nomination."),
    ("verify", "(verify (issuer \"did:key:...\") (at \"...\") (universities \"...\" ...)) reads the nominated keys, challenge and presentation rows from Request. One author and two reviewers need accredited credentials from three distinct listed universities."),
    ("issuer", "The trusted Ed25519 did:key must sign each credential and match its issuer claim."),
    ("at", "The signed RFC 3339 instant must be at or after validFrom and before validUntil for every credential."),
    ("universities", "List at least three distinct organisation names as strings. Each participant must represent a different listed organisation."),
    ("witness", "Attach three (@key \"organisation\" \"vp+jwt\") rows to with-roles. Each wallet signs a presentation of one vc+jwt. Its subject must identify that wallet, the nominated cbclKey and the organisation."),
    ("challenge", "Each presentation id must equal urn:cbcl:witness: followed by the nomination challenge. A proof for a different nomination is invalid."),
];

/// The package identity comes from the host. The optional topic comes from the caller.
pub fn describe(ctx: &DescribeContext, topic: Option<&str>) -> Result<Description, String> {
    if ctx.name != PROFILE {
        return Err("expected lang w3c-researcher-jwt-v1".into());
    }
    let entries: Description = TOPICS
        .iter()
        .filter(|(name, _)| topic.is_none_or(|t| t == *name))
        .map(|&(name, help)| (name.into(), help.into()))
        .collect();
    if entries.is_empty() {
        return Err(format!(
            "unknown cast credential topic {}",
            topic.unwrap_or_default()
        ));
    }
    Ok(entries)
}

struct CastPolicy<'a> {
    issuer: &'a str,
    instant: DateTime<chrono::FixedOffset>,
    universities: std::collections::BTreeSet<&'a str>,
}

fn parse_policy<'a>(
    name: &str,
    scope: Scope,
    forms: &'a [SExpr],
) -> Result<CastPolicy<'a>, &'static str> {
    if name != PROFILE || scope != Scope::Cast {
        return Err("expected a cast-scoped w3c-researcher-jwt-v1 declaration");
    }
    const SYNTAX: &str = "expected (verify (issuer \"did:key:...\") (at \"RFC 3339 instant\") (universities \"...\" ...))";
    let [SExpr::List(call)] = forms else {
        return Err(SYNTAX);
    };
    let [op, issuer, at, SExpr::List(orgs)] = call.as_slice() else {
        return Err(SYNTAX);
    };
    let [head, names @ ..] = orgs.as_slice() else {
        return Err(SYNTAX);
    };
    if !op.is_symbol("verify") || !head.is_symbol("universities") {
        return Err(SYNTAX);
    }
    let (issuer, instant) = policy(issuer, at).ok_or(SYNTAX)?;
    const KEY: &str = "issuer must be a canonical Ed25519 did:key";
    let key = Multikey::parse(issuer.strip_prefix("did:key:").ok_or(KEY)?).map_err(|_| KEY)?;
    if key.codec() != PublicKeyCodec::Ed25519 {
        return Err(KEY);
    }
    VerifyingKey::from_bytes(key.public_key_bytes().try_into().map_err(|_| KEY)?)
        .map_err(|_| KEY)?;
    let mut universities = std::collections::BTreeSet::new();
    for org in names {
        let SExpr::Atom(Atom::Str(s)) = org else {
            return Err("university names must be strings");
        };
        universities.insert(s.as_str());
    }
    if universities.len() < 3 {
        return Err("one author and two reviewers require at least three distinct universities");
    }
    Ok(CastPolicy {
        issuer,
        instant,
        universities,
    })
}

/// The host provides the selected cast target and the signed language body.
pub fn check(ctx: &CheckContext, forms: &[SExpr]) -> Result<(), String> {
    let scope = if ctx.target.is_none() {
        Scope::Cast
    } else {
        Scope::Act
    };
    parse_policy(&ctx.language.name, scope, forms)?;
    Ok(())
}

/// Read the verify expression from request.policy and the presentations from
/// request.evidence. Bind them to request.cast and request.statement.
pub fn verify(request: Request) -> Verdict {
    let Ok(policy) = parse_policy(&request.name, request.scope, &request.policy) else {
        report(1);
        return Verdict::Invalid;
    };
    verify_cast(&request, &policy).unwrap_or_else(|| {
        report(2);
        Verdict::Invalid
    })
}

fn verify_cast(c: &Request, policy: &CastPolicy<'_>) -> Option<Verdict> {
    // The policy is for one author and two independent reviewers.
    let cast = &c.cast;
    let reviewers = cast.indexed.get("reviewer")?;
    let author = cast.singleton.get("author")?;
    if cast.singleton.len() != 1
        || cast.indexed.len() != 1
        || reviewers.len() != 2
        || reviewers.contains(author)
    {
        return None;
    }
    let SExpr::List(rows) = &c.evidence else {
        return None;
    };
    if rows.len() != 3 {
        return None;
    }
    let mut keys = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    for row in rows {
        let SExpr::List(xs) = row else { return None };
        let [SExpr::Atom(Atom::Symbol(key)), SExpr::Atom(Atom::Str(name)), SExpr::Atom(Atom::Str(jwt))] =
            xs.as_slice()
        else {
            return None;
        };
        if !keys.insert(key)
            || !seen.insert(name)
            || !policy.universities.contains(name.as_str())
            || (key != &author.0 && !reviewers.iter().any(|k| k.0 == *key))
        {
            return None;
        }
        let result = presentation(c, key, name, jwt, policy.issuer, policy.instant)?;
        if result != Verdict::Valid {
            return Some(result);
        }
    }
    Some(Verdict::Valid)
}

fn presentation(
    c: &Request,
    key: &str,
    org: &str,
    jwt: &str,
    trusted_issuer: &str,
    instant: DateTime<chrono::FixedOffset>,
) -> Option<Verdict> {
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
    let trusted = issuer == trusted_issuer;
    if !trusted {
        report(6);
    }
    Some(Verdict::check(trusted))
}
