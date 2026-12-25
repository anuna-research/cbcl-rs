//! Fixed, offline W3C VC 2.0 JOSE profile for the peer review example.
//!
//! Each proof is a single compact vp+jwt with one enveloped vc+jwt.
//! Both keys are Ed25519 did:key identifiers. The holder and issuer are
//! independent. The signed dialect supplies the accepted issuer set and
//! historical eligibility instant. No implicit network or wall clock.
#![forbid(unsafe_code)]

include!("schema.rs");
use cbcl_core::witness::{LanguageModule, Phase, Profiles};
use std::sync::OnceLock;

pub struct Researcher;

impl Profiles for Researcher {
    fn language(&self, name: &str, _: &str, _: Phase) -> Option<&LanguageModule> {
        static MODULE: OnceLock<LanguageModule> = OnceLock::new();
        (name == PROFILE).then(|| {
            MODULE.get_or_init(|| {
                LanguageModule::new(include_bytes!("researcher.wasm"))
                    .expect("bundled Researcher module")
                    .with_reasons(&[
                        "invalid researcher verifier declaration",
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
