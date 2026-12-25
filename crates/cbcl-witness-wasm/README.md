# cbcl-witness-wasm

Build an isolated witness adapter with `abi::Request` and the
`witness_adapter!` macro. The default build includes the guest interface.
The host-only `runtime` feature adds the pinned Wasmi interpreter, fuel
accounting and bounded memory.

```rust
use cbcl_witness_wasm::{abi::Request, Verdict};

fn check(_request: Request) -> Verdict {
    Verdict::Invalid
}
cbcl_witness_wasm::witness_adapter!(check);
```

For an adapter that needs the authenticated signer independently of any
participant binding, use `abi::SignedRequest` and `witness_adapter!(v2, check)`.
The signer is absent during validation and present during evaluation. The
`cbcl_run_v2` entry point selects a separate execution profile and pin.
Existing `cbcl_run` modules retain their v1 request format and pins.

For a verifying host, enable `cbcl-witness/wasm`. Its policy interpreter
checks the signed semantics pin, resolves declared inputs, reserves the
fuel budget and converts the execution result into the protocol verdict.
Guest modules are installed locally and have no host imports.
