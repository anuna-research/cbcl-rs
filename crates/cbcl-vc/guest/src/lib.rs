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
use cbcl_witness_wasm::{abi::Request, Verdict};
use chrono::DateTime;
use ed25519_dalek::{Signature, VerifyingKey};
use serde::{de::DeserializeOwned, Deserialize};

include!("../../src/schema.rs");
cbcl_witness_wasm::witness_adapter!(run, report);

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

pub fn run(request: Request) -> Verdict {
    check(&request).unwrap_or_else(|| {
        report(2);
        Verdict::Invalid
    })
}

fn check(c: &Request) -> Option<Verdict> {
    let [issuer, at, SExpr::List(orgs)] = c.policy.as_slice() else {
        return None;
    };
    let (trusted_issuer, instant) = policy(issuer, at)?;
    let [universities, allowed @ ..] = orgs.as_slice() else {
        return None;
    };
    if c.name != PROFILE
        || c.scope != cbcl_witness_wasm::Scope::Cast
        || !universities.is_symbol("universities")
        || !allowed
            .iter()
            .all(|s| matches!(s, SExpr::Atom(Atom::Str(_))))
    {
        report(1);
        return Some(Verdict::Invalid);
    }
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
        let [SExpr::Atom(Atom::Symbol(key)), org @ SExpr::Atom(Atom::Str(name)), SExpr::Atom(Atom::Str(jwt))] =
            xs.as_slice()
        else {
            return None;
        };
        if !keys.insert(key)
            || !seen.insert(name)
            || !allowed.contains(org)
            || (key != &author.0 && !reviewers.iter().any(|k| k.0 == *key))
        {
            return None;
        }
        let result = presentation(c, key, name, jwt, trusted_issuer, instant)?;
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
