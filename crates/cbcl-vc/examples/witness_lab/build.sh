#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../../.." && pwd)"
cd "$root"
out="${CARGO_TARGET_DIR:-$root/target}/witness-lab"
bindgen="${WASM_BINDGEN:-wasm-bindgen}"
locked="$(awk '/^name = "wasm-bindgen"$/{getline; gsub(/version = |"/, ""); print; exit}' Cargo.lock)"
if [[ "$("$bindgen" --version)" != "wasm-bindgen $locked" ]]; then
  echo "Set WASM_BINDGEN to wasm-bindgen-cli $locked (matching Cargo.lock)." >&2
  exit 1
fi
RUSTFLAGS="--remap-path-prefix=$root=/cbcl-rs --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo" \
    cargo build --release --locked --target wasm32-unknown-unknown -p cbcl-vc --example witness_lab
mkdir -p "$out"
"$bindgen" "${CARGO_TARGET_DIR:-$root/target}/wasm32-unknown-unknown/release/examples/witness_lab.wasm" \
    --target web --no-typescript --out-dir "$out" --out-name lab
cp "$here"/web/* "$out/"
echo "Built $out"
