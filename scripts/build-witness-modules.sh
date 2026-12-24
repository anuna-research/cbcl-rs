#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export RUSTUP_TOOLCHAIN=1.95.0
export RUSTFLAGS="--remap-path-prefix=$PWD=/cbcl --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo -C link-arg=--max-memory=16777216"
cargo build --locked -p cbcl-spindle-guest --lib --example witness_fixture --release --target wasm32-unknown-unknown
release=${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
unset RUSTFLAGS
cargo build --locked --manifest-path tools/witness-pack/Cargo.toml
for pair in "cbcl_spindle_guest:crates/cbcl-spindle/src/spindle" "examples/witness_fixture:crates/cbcl-parser/tests/witness_fixture"; do
    cp "$release/${pair%:*}.wasm" "$release/packed.wasm"
    "$CARGO_TARGET_DIR/debug/witness-pack" "$release/packed.wasm"
    if [ "${1:-}" = --check ]; then
        cmp "$release/packed.wasm" "${pair#*:}.wasm"
    else
        cp "$release/packed.wasm" "${pair#*:}.wasm"
        chmod 644 "${pair#*:}.wasm"
    fi
done
