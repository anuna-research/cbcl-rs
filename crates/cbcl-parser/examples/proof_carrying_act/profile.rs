use cbcl_core::witness::{LanguageModule, Phase, Profiles};
use std::sync::OnceLock;

pub struct Routes;

impl Profiles for Routes {
    fn language(&self, name: &str, _: &str, _: Phase) -> Option<&LanguageModule> {
        static MODULE: OnceLock<LanguageModule> = OnceLock::new();
        (name == "route-certificate-v1").then(|| {
            MODULE.get_or_init(|| {
                LanguageModule::new(include_bytes!("route.wasm"))
                    .expect("bundled Routes module")
                    .with_reasons(&["certificate does not establish this route and cost"])
            })
        })
    }
}
