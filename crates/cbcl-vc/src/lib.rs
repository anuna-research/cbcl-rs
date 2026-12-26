//! Offline researcher credential profiles. The act-only profile binds the
//! credential DID to the authenticated actor. The presentation profile also
//! permits a distinct wallet key and participants in a cast. Both evaluate
//! the issuer set and eligibility instant supplied by the pinned dialect.
#![forbid(unsafe_code)]

include!("schema.rs");
use cbcl_core::witness::{Request, Verdict, Verifier};
use cbcl_witness_wasm::LanguageModule;
use std::sync::OnceLock;

pub struct Researcher;

impl Researcher {
    pub fn module(name: &str) -> Option<&LanguageModule> {
        static MODULE: OnceLock<LanguageModule> = OnceLock::new();
        static SAME_KEY: OnceLock<LanguageModule> = OnceLock::new();
        if name == SAME_KEY_PROFILE {
            return Some(SAME_KEY.get_or_init(|| {
                LanguageModule::new(include_bytes!("same_key.wasm"))
                    .expect("bundled same-key researcher module")
                    .with_reasons(&[
                        "expected an act-scoped verify call with an Ed25519 issuer and RFC 3339 instant",
                        "invalid researcher credential or issuer signature",
                        "expected an authenticated act signer",
                        "credential subject or organisation does not match the act",
                        "credential is outside its eligibility interval",
                        "credential issuer is outside the accepted set",
                    ])
            }));
        }
        (name == PROFILE).then(|| {
            MODULE.get_or_init(|| {
                LanguageModule::new(include_bytes!("researcher.wasm"))
                    .expect("bundled Researcher module")
                    .with_reasons(&[
                        "expected a cast-scoped verify call with an Ed25519 issuer, RFC 3339 instant and three or more distinct universities",
                        "invalid credential, presentation or signature",
                        "presentation is bound to a different proposal",
                        "credential key or organisation does not match",
                        "credential is outside its eligibility interval",
                        "credential issuer is outside the accepted set",
                    ])
            })
        })
    }
}

impl Verifier for Researcher {
    fn verify(&self, request: &Request<'_>) -> Verdict {
        Self::module(request.obligation.language).map_or(Verdict::Unknown, |m| m.verify(request))
    }
}
