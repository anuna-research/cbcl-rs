//! Unlike ordinary v3 packages we need the host-validated package identity
//! to dispatch recursive calls. The outermost call owns the only store.
use super::*;
use std::{cell::RefCell, sync::atomic::AtomicU32};
thread_local! {
    pub(super) static INPUT:RefCell<Vec<u8>>=const {RefCell::new(Vec::new())};
}
#[allow(unsafe_code)] // Fixed ABI export in this standalone Wasm module.
#[no_mangle]
pub(super) static cbcl_reason: AtomicU32 = AtomicU32::new(0);

#[allow(unsafe_code)] // Fixed ABI export in this standalone Wasm module.
#[no_mangle]
pub extern "C" fn cbcl_buffer(len: u32) -> *mut u8 {
    INPUT.with_borrow_mut(|buf| {
        buf.resize(len as usize, 0);
        buf.as_mut_ptr()
    })
}
#[allow(unsafe_code)] // Fixed ABI export in this standalone Wasm module.
#[no_mangle]
pub extern "C" fn cbcl_run_pinned() -> i32 {
    INPUT.with_borrow(|buf| match postcard::take_from_bytes(buf) {
        Ok((input, [])) => match verify(input) {
            Verdict::Valid => 2,
            Verdict::Unknown => 1,
            Verdict::Invalid => 0,
        },
        _ => 0,
    })
}
