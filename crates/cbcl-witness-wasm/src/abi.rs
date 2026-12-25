//! Wire contract for isolated witness adapters. The host is the only encoder.
//! Discriminants and field order are part of the signed execution profile.
use alloc::{string::String, vec::Vec};
use cbcl_core::{message::Message, role::Cast, sexpr::SExpr, witness::Scope};
use serde::Deserialize;

/// The owned guest counterpart of the host's borrowed witness request.
#[derive(Deserialize)]
pub struct Request {
    pub name: String,
    pub policy: Vec<SExpr>,
    pub scope: Scope,
    pub signer: String,
    pub simple: Message,
    pub cast: Cast,
    pub statement: String,
    pub evidence: SExpr,
}

impl Request {
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let (request, tail) = postcard::take_from_bytes(bytes).ok()?;
        tail.is_empty().then_some(request)
    }
}

/// Guest exports for a fresh single-use wasm32 instance. No host imports.
#[macro_export]
macro_rules! witness_adapter {
    // Optionally publish a one-based local catalogue index to the host.
    ($run:path, $report:ident) => {
        $crate::witness_adapter!($run);
        $crate::witness_adapter!(@report $report);
    };
    (@report $report:ident) => {
        fn $report(code: u32) {
            #[cfg(target_arch = "wasm32")]
            {
                use core::sync::atomic::{AtomicU32, Ordering};
                #[no_mangle]
                static cbcl_reason: AtomicU32 = AtomicU32::new(0);
                cbcl_reason.store(code, Ordering::Relaxed);
            }
            #[cfg(not(target_arch = "wasm32"))]
            let _ = code;
        }
    };
    ($run:path) => {
        $crate::witness_adapter!(@exports $run);
    };
    (@exports $run:path) => {
        #[cfg(target_arch = "wasm32")]
        mod exports {
            use $crate::{abi::Request, Verdict};
            use super::*;
            std::thread_local! {
                pub(super) static INPUT: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
            }
            #[no_mangle]
            pub extern "C" fn cbcl_buffer(len: u32) -> *mut u8 {
                INPUT.with_borrow_mut(|input| {
                    input.resize(len as usize, 0);
                    input.as_mut_ptr()
                })
            }
            #[no_mangle]
            pub extern "C" fn cbcl_run() -> i32 {
                let result = INPUT.with_borrow(|input| Request::decode(input).map($run));
                match result {
                    Some(Verdict::Valid) => 2,
                    Some(Verdict::Unknown) => 1,
                    _ => 0,
                }
            }
        }
    };
}
