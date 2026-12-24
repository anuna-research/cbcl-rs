#!/usr/bin/env bash
# Cargo includes host dependencies in target crate disambiguators. These
# influence symbol ordering and optimization even after stripping symbols.
set -eu
args=("$@")
target=
metadata=
for ((i=1; i<${#args[@]}; i++)); do
    case "${args[i-1]}" in
        --target) target=${args[i]} ;;
        -C) if [[ ${args[i]} == metadata=* ]]; then metadata=$i; fi ;;
    esac
done

# Leave compiler probes, build scripts and proc macros alone.
if [[ $target == wasm32-unknown-unknown && -n ${CARGO_CRATE_NAME:-} ]]; then
    lock="$(dirname "$0")/guest-metadata.txt"
    id=$(awk -v name="$CARGO_CRATE_NAME" -v version="$CARGO_PKG_VERSION" \
        '$1 == name && $2 == version { print $3 }' "$lock")
    if [[ -z $metadata || ! $id =~ ^[0-9a-f]{16}$ ]]; then
        echo "Cannot pin rustc metadata for $CARGO_CRATE_NAME $CARGO_PKG_VERSION. Check $lock and the pinned Cargo flags." >&2
        exit 1
    fi
    args[metadata]="metadata=$id"
fi
exec "${args[@]}"
