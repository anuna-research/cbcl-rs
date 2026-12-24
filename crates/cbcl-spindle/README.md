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

The checked-in module is the replay artifact. A toolchain version alone does
not guarantee identical output across build hosts. If `--check` reports a
difference, compare the files and their semantics pins before publishing.
Keep the original bytes for existing dialects.

The [build script](../../scripts/build-witness-modules.sh) remaps source paths
and builds the [guest](guest/src/lib.rs) with its locked dependencies.
The [packer](../../tools/witness-pack/src/main.rs) strips unused JavaScript
exports, replaces the linked JavaScript throw hook with a trap, and traps
floating-point arithmetic outside the supported Spindle fragment.
The runtime independently checks the resulting module.

To publish a new guest, run the script without `--check`, update the example
and test pins and reissue affected dialects. Retain the previous module for
historical replay. See the [execution profile](../../docs/reference/witnesses.md#pinning-execution)
for the signed format, resource limits and verification boundary.
