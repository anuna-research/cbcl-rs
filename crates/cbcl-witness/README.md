# cbcl-witness

Use the reference policy interpreter for CBCL cast and act witnesses.
The library handles policy validation, evidence, source-thread replay,
diagnostics and static coordination analysis. It supports `no_std` with
`alloc` when you disable default features.

Use `AdmissionMonitor::new` for the built-in rules. For pinned language
adapters, enable the `wasm` feature and use `AdmissionMonitor::with_profiles`.
Register only the exact agreed modules. Unavailable profiles leave a
required check pending.

```rust
use cbcl_core::witness::Verifier;
use cbcl_witness::{Evidence, NoProfiles, Policy};

let policy = Policy { profiles: NoProfiles, evidence: Evidence::default() };
let verifier: &dyn Verifier = &policy;
```

The host remains responsible for authenticating the complete signed
message and retaining the immutable evidence for replay. A witness
verdict alone never establishes causal or role conformance.
