//! One checked guest shared by the parser and quorum fixtures.
use cbcl_witness_wasm::LanguageModule;
use std::sync::OnceLock;

pub const FIXTURE_PIN: &str =
    "f12207bf36503eb4fc0219acc1c57e2b920a5322fccfdd285b0287a0caea3aa501d4a";

pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        let module = LanguageModule::new(include_bytes!("../witness_fixture.wasm")).unwrap();
        assert_eq!(module.semantics(), FIXTURE_PIN);
        module
    })
}
