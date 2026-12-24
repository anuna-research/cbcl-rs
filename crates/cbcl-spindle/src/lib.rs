//! Content-addressed Spindle adapter. See guest/src for the metered code.
#![forbid(unsafe_code)]
use cbcl_core::witness::{Check, LanguageModule, NoProfiles, Phase, Profiles, Verdict};
use std::sync::OnceLock;

/// Compiles once. Every invocation gets a fresh store.
pub fn module() -> &'static LanguageModule {
    static MODULE: OnceLock<LanguageModule> = OnceLock::new();
    MODULE.get_or_init(|| {
        LanguageModule::new(include_bytes!("spindle.wasm")).expect("bundled Spindle module")
    })
}

pub struct Spindle<P = NoProfiles>(pub P);

impl Spindle {
    pub fn new() -> Self {
        Self(NoProfiles)
    }
}

impl<P: Profiles> Profiles for Spindle<P> {
    fn verify(&self, request: &Check<'_>) -> Verdict {
        self.0.verify(request)
    }

    fn language(&self, name: &str, pin: &str, phase: Phase) -> Option<&LanguageModule> {
        if name == "spindle" && module().semantics() == pin {
            Some(module())
        } else {
            self.0.language(name, pin, phase)
        }
    }
}

impl Default for Spindle {
    fn default() -> Self {
        Self::new()
    }
}

#[test]
fn pinned_module() {
    assert!(include_str!("../examples/treasury.cbcl").contains(module().semantics()));
}
