//! Run the published Rust examples with the workspace versions of each crate.
//! Keep the host packages out of the core and parser dependency graphs.

#[doc = include_str!("../../../docs/guide/quick-start.md")]
pub mod quick_start {}
#[doc = include_str!("../../../docs/guide/rust.md")]
pub mod greeting {}
#[doc = include_str!("../../../docs/guide/rust-host.md")]
pub mod receiver {}
#[doc = include_str!("../../../docs/concepts/example-coin.md")]
pub mod coin {}
#[doc = include_str!("../../../docs/concepts/hlc-registers.md")]
pub mod clock {}
#[doc = include_str!("../../../docs/concepts/long-lived-protocols.md")]
pub mod identities {}
#[doc = include_str!("../../../crates/cbcl-parser/README.md")]
pub mod parser {}
#[doc = include_str!("../../../crates/cbcl-core/ADMISSION.md")]
pub mod admission {}
