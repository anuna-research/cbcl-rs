#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
case "$*" in
    ""|--check) ;;
    *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

export RUSTUP_TOOLCHAIN=1.95.0
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
# Cargo does not track changes to the wrapper's metadata lock. Never reuse
# guest objects from a previous build, including an ordinary workspace build.
mkdir -p "$CARGO_TARGET_DIR"
guest=$(mktemp -d "$CARGO_TARGET_DIR/witness-guest.XXXXXXXX")
trap 'rm -rf "$guest"' EXIT
(
    export CARGO_TARGET_DIR="$guest"
    export RUSTC_WRAPPER="$PWD/tools/witness-pack/guest-rustc.sh"
    sep=$(printf '\037')
    export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$PWD=/cbcl${sep}--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo${sep}-C${sep}link-arg=--max-memory=16777216"
    cargo build --locked -p cbcl-spindle-guest --lib --example witness_fixture --example route --release --target wasm32-unknown-unknown
    cargo build --locked -p cbcl-thread-guest --lib --release --target wasm32-unknown-unknown
    cargo build --locked -p cbcl-vc-guest --lib --example same_key --release --target wasm32-unknown-unknown
)
release="$guest/wasm32-unknown-unknown/release"
cargo build --locked --manifest-path tools/witness-pack/Cargo.toml
for pair in \
    "cbcl_spindle_guest:crates/cbcl-spindle/src/spindle" \
    "examples/same_key:crates/cbcl-vc/src/same_key" \
    "cbcl_thread_guest:crates/cbcl-thread/src/thread" \
    "cbcl_vc_guest:crates/cbcl-vc/src/researcher" \
    "examples/route:crates/cbcl-parser/examples/proof_carrying_act/route" \
    "examples/witness_fixture:crates/cbcl-parser/tests/witness_fixture"; do
    module="$release/${pair%:*}.wasm"
    tracked="${pair#*:}.wasm"
    "$CARGO_TARGET_DIR/debug/witness-pack" "$module"
    if [ "${1:-}" = --check ]; then
        cmp "$module" "$tracked"
        echo "Reproduced $tracked byte-for-byte"
    else
        cp "$module" "$tracked"
        chmod 644 "$tracked"
    fi
done
