//! Optional, read-only entry points on a v3 language package.
//! Each call uses its own input buffer and a new metered Wasm instance.
use alloc::{string::String, vec::Vec};
use cbcl_core::{sexpr::SExpr, shape::TypeConstraint};
use serde::{Deserialize, Serialize};

/// The host derives these from the pinned obligation. No policy or act.
#[derive(Serialize, Deserialize)]
pub struct DescribeContext {
    pub name: String,
    pub pin: String,
}

/// The selected dialect definition, projected to the target and its field
/// constraints. None denotes cast. No live message, signer or attachment.
#[derive(Serialize, Deserialize)]
pub struct CheckContext {
    pub language: DescribeContext,
    pub dialect: String,
    pub target: Option<String>,
    pub fields: Vec<(String, TypeConstraint)>,
}

/// Flat topic/text pairs keep the host decoder independent of guest recursion.
pub type Description = Vec<(String, String)>;
pub const MAX_REPLY: usize = 16 * 1024;

#[doc(hidden)]
pub fn reply<I: for<'a> Deserialize<'a>, O: Serialize>(
    buffer: &mut Vec<u8>,
    f: impl FnOnce(I) -> Result<O, String>,
) -> u64 {
    let Ok((input, [])) = postcard::take_from_bytes::<I>(buffer) else {
        return 0;
    };
    let response = f(input);
    buffer.resize(MAX_REPLY, 0);
    let Ok(out) = postcard::to_slice(&response, buffer) else {
        return 0;
    };
    ((out.len() as u64) << 32) | (out.as_ptr() as u32 as u64)
}

#[doc(hidden)]
pub fn describe(
    buffer: &mut Vec<u8>,
    f: impl FnOnce(&DescribeContext, Option<&str>) -> Result<Description, String>,
) -> u64 {
    reply(buffer, |(ctx, topic): (DescribeContext, Option<String>)| {
        f(&ctx, topic.as_deref())
    })
}

#[doc(hidden)]
pub fn check(
    buffer: &mut Vec<u8>,
    f: impl FnOnce(&CheckContext, &[SExpr]) -> Result<(), String>,
) -> u64 {
    reply(buffer, |(ctx, policy): (CheckContext, Vec<SExpr>)| {
        f(&ctx, &policy)
    })
}

/// Add optional tooling exports alongside witness_adapter! in the same module.
/// The original cbcl_run export remains the only verification entry point.
#[macro_export]
macro_rules! inspection_adapter {
    ($describe:path, $check:path) => {
        #[cfg(target_arch = "wasm32")]
        #[no_mangle]
        pub extern "C" fn cbcl_describe() -> u64 {
            exports::INPUT.with_borrow_mut(|buf| $crate::inspection::describe(buf, $describe))
        }

        #[cfg(target_arch = "wasm32")]
        #[no_mangle]
        pub extern "C" fn cbcl_check() -> u64 {
            exports::INPUT.with_borrow_mut(|buf| $crate::inspection::check(buf, $check))
        }
    };
}
