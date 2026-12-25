#!/bin/sh
# Check normal edges in isolation. Workspace dev dependencies intentionally
# enable the Wasm runtime for differential tests.
set -eu
cd "$(dirname "$0")/.."

check_tree() {
    package=$1
    features=$2
    unexpected=$3
    tree=$(cargo tree --locked --prefix none --edges normal -p "$package" "$features")
    if printf '%s\n' "$tree" | grep -E "^($unexpected) " ; then
        echo "Unexpected witness dependency in $package $features" >&2
        exit 1
    fi
}

check_tree cbcl-core --all-features 'cbcl-witness-wasm|wasmi|wasmparser|postcard'
check_tree cbcl-parser --all-features 'cbcl-witness-wasm|wasmi|wasmparser|postcard'
check_tree cbcl-witness-wasm --no-default-features 'wasmi|wasmparser'
