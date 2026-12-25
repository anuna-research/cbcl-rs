//! The CBCL guest wire format. Enable `runtime` only on a verifying host.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod abi;
pub use cbcl_core::witness::{Scope, Verdict};
#[cfg(feature = "runtime")]
mod runtime;
#[cfg(feature = "runtime")]
pub use runtime::{LanguageModule, Trap, MAX_REQUEST};
