use cbcl_core::witness::LanguageModule;
use std::sync::OnceLock;
pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        LanguageModule::new(include_bytes!(
            "../../../cbcl-parser/tests/witness_fixture.wasm"
        ))
        .unwrap()
    })
}
