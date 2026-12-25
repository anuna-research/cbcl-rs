//! One checked guest shared by the parser and quorum fixtures.
use cbcl_witness::LanguageModule;
use std::sync::OnceLock;

pub const FIXTURE_PIN: &str =
    "f12202df090aa07503e0c75b968ecb209f03a686ad863456d43d051b4fc1ea252b74a";

pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        let module = LanguageModule::new(include_bytes!("../witness_fixture.wasm")).unwrap();
        assert_eq!(module.semantics(), FIXTURE_PIN);
        module
    })
}
