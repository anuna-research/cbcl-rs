# cbcl-core

Use `cbcl-core` to embed the Common Business Communication Language (CBCL)
runtime in a Rust application. It provides typed messages and dialects,
canonical S-expression serialization, verification, and state derived from
accepted acts. Use the companion `cbcl-parser` crate for text input.

```sh
cargo add cbcl-core
```

For a `no_std` application with an allocator, disable the default features.
Enable the `serde` feature when you need Serde support.

The witness interface is independent of the policy language and Wasm.
`admission::AdmissionMonitor::new` defers guarded acts without a verifier.
Use `with_verifier` to bind a trusted interpreter for the entire monitor,
or use `cbcl_witness::AdmissionMonitor` for the reference policy.

[API reference](https://docs.rs/cbcl-core) · [CBCL project](https://github.com/anuna-research/cbcl-rs)
