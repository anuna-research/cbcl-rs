#!/usr/bin/env bash
# Link the two Lean models without making Mathlib a dependency of CBCL core.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
revision=$(sed -n 's/^spindle-core = .*rev = "\([0-9a-f]*\)".*/\1/p' crates/cbcl-spindle/guest/Cargo.toml)
test "${#revision}" -eq 40
# A prebuilt sibling tree may be used if its Lean sources match the Cargo pin.
if [ -z "${SPINDLE_ROOT:-}" ]; then
  SPINDLE_ROOT=$(cargo metadata --locked --format-version 1 --filter-platform "$(rustc -vV | sed -n 's/^host: //p')" |
    python3 -c 'import json,pathlib,sys
p, = (p for p in json.load(sys.stdin)["packages"] if p["name"] == "spindle-core")
print(pathlib.Path(p["manifest_path"]).parents[2])')
fi
git -C "$SPINDLE_ROOT" diff --exit-code "$revision" -- lean/
test -z "$(git -C "$SPINDLE_ROOT" ls-files --others --exclude-standard -- 'lean/*.lean')"
(cd lean-cbcl && lake build LeanCbcl.SpindleBindings)
cd "$SPINDLE_ROOT/lean"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake build Spindle.Modal.Reason
# Use Spindle's own Lake environment for Mathlib and its transitive imports.
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env bash -c 'export LEAN_PATH="$1/lean-cbcl/.lake/build/lib/lean:$LEAN_PATH"
    lean -DwarningAsError=true --run "$1/lean-cbcl/SpindleBridge.lean"' _ "$root" >"$out" || { cat "$out" >&2; exit 1; }
diff -u "$root/crates/cbcl-spindle/tests/data/modal.txt" "$out"
echo "Spindle modal closure and CBCL witness bridge checked against $revision"
