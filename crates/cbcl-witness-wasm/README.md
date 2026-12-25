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

For a verifying host, enable `cbcl-witness/wasm`. Its policy interpreter
checks the signed semantics pin, resolves declared inputs, reserves the
fuel budget and converts the execution result into the protocol verdict.
Guest modules are installed locally and have no host imports.
