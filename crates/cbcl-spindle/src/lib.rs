//! Content-addressed Spindle adapter. See guest/src for the metered code.
#![forbid(unsafe_code)]
use cbcl_witness_wasm::LanguageModule;
use std::sync::OnceLock;

/// Compiles once. Every invocation gets a fresh store.
pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        LanguageModule::new(include_bytes!("spindle.wasm"))
            .expect("bundled Spindle module")
            .with_reasons(&[
                "invalid Spindle theory or question",
                "a Spindle question does not accept attached evidence",
                "Spindle grounding failed, check input types and expansion limits",
                "Spindle could not evaluate the theory",
                "the theory proves an opposing conclusion",
                "the theory refutes the requested conclusion",
                "the theory neither proves nor refutes the requested conclusion",
                "Spindle query requires an available scalar of the declared sort for each variable",
            ])
    })
}

#[test]
fn pinned_module() {
    assert!(include_str!("../examples/treasury.cbcl").contains(module().semantics()));
}
