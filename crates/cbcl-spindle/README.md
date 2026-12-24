# Spindle witness adapter

The host registers the bundled WebAssembly guest with `Spindle::new()`.
Use `cbcl_spindle::module().semantics()` for the [versioned semantics pin](../../docs/reference/witnesses.md#wasm-versioning).
It covers the execution profile and the exact guest bytes.
The [treasury](examples/treasury.cbcl) is a complete example.

```sh
cargo run --locked -p cbcl-spindle --example mint
cargo test --locked -p cbcl-spindle
```

## Rebuilding the guest

Install the pinned Rust toolchain, then compare both the Spindle module and
the independent test guest against the tracked files.

```sh
rustup toolchain install 1.95.0 --profile minimal --target wasm32-unknown-unknown
scripts/build-witness-modules.sh --check
```

The checked-in module is the replay artifact. The [build script](../../scripts/build-witness-modules.sh)
builds the [guest](guest/src/lib.rs) from source in a fresh directory,
remaps source paths and compares both packed modules byte for byte.

Cargo can give a Wasm crate different `-C metadata` values when its build
scripts or procedural macros target different hosts. That changes generated
code even with the same toolchain and `Cargo.lock`. The [compiler wrapper](../../tools/witness-pack/guest-rustc.sh)
applies the [original v1 metadata values](../../tools/witness-pack/guest-metadata.txt)
only to Wasm target crates. Host tools keep Cargo's defaults. The build
fails if a guest crate and version have no unique entry.

When updating dependencies, retain the entries for unchanged crates. For
each new crate and package version, record the `-C metadata` value from
the corresponding `--target wasm32-unknown-unknown` compiler command in
a verbose build with the pinned toolchain. The values are compiler inputs.
`Cargo.lock` still pins the sources and `--check` still compares every byte.
Verify the result on both macOS arm64 and Linux x86-64 before publishing.

The [packer](../../tools/witness-pack/src/main.rs) strips unused JavaScript
exports, replaces the linked JavaScript throw hook with a trap, and traps
floating-point arithmetic outside the supported Spindle fragment.
The runtime independently checks the resulting module.

To publish a new guest, run the script without `--check`, update the example
and test pins and reissue affected dialects. Retain the previous module for
historical replay. See the [execution profile](../../docs/reference/witnesses.md#pinning-execution)
for the signed format, resource limits and verification boundary.
