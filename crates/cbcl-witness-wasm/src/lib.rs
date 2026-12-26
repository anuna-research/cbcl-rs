//! The CBCL guest wire format. Enable `runtime` only on a verifying host.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod abi;
pub mod inspection;
pub use cbcl_core::witness::{Scope, Verdict};
#[cfg(feature = "runtime")]
mod runtime;
#[cfg(feature = "runtime")]
pub use runtime::{InspectionError, LanguageModule, Modules, Trap, MAX_REQUEST};
