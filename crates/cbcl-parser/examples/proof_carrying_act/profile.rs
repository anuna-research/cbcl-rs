use cbcl_witness_wasm::LanguageModule;
use std::sync::OnceLock;
pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        LanguageModule::new(include_bytes!("route.wasm"))
            .expect("bundled Routes module")
            .with_reasons(&["certificate does not establish this route and cost"])
    })
}
