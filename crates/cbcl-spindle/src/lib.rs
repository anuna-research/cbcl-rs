//! Content-addressed Spindle adapter. See guest/src for the metered code.
#![forbid(unsafe_code)]
use cbcl_core::witness::{LanguageModule, NoProfiles, Phase, Profiles};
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
            ])
    })
}

pub struct Spindle<P = NoProfiles>(pub P);

impl Spindle {
    pub fn new() -> Self {
        Self(NoProfiles)
    }
}

impl<P: Profiles> Profiles for Spindle<P> {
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
