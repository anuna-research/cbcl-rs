//! A pinned CBCL language package and helpers to construct its inline evidence.
#![forbid(unsafe_code)]

use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use cbcl_core::{
    message::Message,
    sexpr::{Atom, SExpr},
};
use cbcl_witness_wasm::LanguageModule;
use std::sync::OnceLock;

pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        LanguageModule::new(include_bytes!("thread.wasm"))
            .expect("bundled CBCL thread verifier")
            .with_reasons(&[
                "invalid CBCL verification policy or thread selector",
                "invalid transcript or source signature",
                "source dialect, root or trusted opener mismatch",
                "source admission failed or cyclic dependency",
                "source query unsatisfied or ill-typed",
                "source history or verifier unavailable",
            ])
    })
}

/// Sign canonical_encode(SExpr::from(message)) before calling. The first
/// envelope is the sealed source root. No precomputed state is trusted.
pub fn transcript<'a>(
    definition: SExpr,
    envelopes: impl IntoIterator<Item = (&'a Message, &'a [u8; 64])>,
) -> SExpr {
    let mut out = vec![SExpr::Atom(Atom::Symbol("transcript".into())), definition];
    out.extend(envelopes.into_iter().map(|(message, signature)| {
        SExpr::List(vec![
            SExpr::from(message),
            SExpr::Atom(Atom::Str(URL_SAFE_NO_PAD.encode(signature))),
        ])
    }));
    SExpr::List(out)
}
