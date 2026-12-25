//! One checked guest shared by the parser and quorum fixtures.
use cbcl_witness_wasm::LanguageModule;
use std::sync::OnceLock;

pub const FIXTURE_PIN: &str =
    "f12205cc322d90e9a075d9c0beaaaa70b62896d4f7734db89b4fc7c590d657759e1d6";

pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        let module = LanguageModule::new(include_bytes!("../witness_fixture.wasm")).unwrap();
        assert_eq!(module.semantics(), FIXTURE_PIN);
        module
    })
}
