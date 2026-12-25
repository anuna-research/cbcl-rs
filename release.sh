#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Rehearse with ./release.sh --dry-run X.Y.Z, then release with ./release.sh X.Y.Z.
# Rust, Lean and package gates run in a temporary checkout before the atomic
# push. Registry uploads follow the push. Resume with --publish-only X.Y.Z.
set -euo pipefail
cd "$(dirname "$0")"
root=$(pwd -P)
fail() { printf 'release: %s\n' "$*" >&2; exit 1; }
usage() {
    cat <<'EOF'
Usage: ./release.sh [--dry-run | --publish-only] X.Y.Z
  --dry-run       Rehearse the full preflight from clean, synchronized main.
  X.Y.Z           Run the gates, commit, tag, push, then publish Rust and npm.
  --publish-only  Resume missing uploads from the annotated tag on origin.
Requires crates.io and npm credentials, Rust, Lean, Node, wasm-bindgen and Python 3.11+.
EOF
}
mode=release
case ${1:-} in
    --help|-h) usage; exit 0 ;;
    --dry-run|--publish-only) mode=${1#--}; shift ;;
esac
[[ $# == 1 ]] || { usage >&2; exit 1; }
version=$1
[[ $version =~ ^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$ ]] || fail 'Expected stable X.Y.Z.'
tag=v$version
npm_registry=https://registry.npmjs.org
for tool in cargo curl git lake make node npm python3; do
    command -v "$tool" >/dev/null || fail "Missing tool: $tool"
done
python=python3
if ! "$python" -c 'import tomllib' 2>/dev/null; then
    for python in python3.14 python3.13 python3.12 python3.11; do
        command -v "$python" >/dev/null && break
    done
fi
"$python" -c 'import tomllib' 2>/dev/null || fail 'Python 3.11+ with tomllib is required.'
"$python" - <<'PY'
import os, pathlib, tomllib
home = pathlib.Path(os.environ.get('CARGO_HOME', pathlib.Path.home()/'.cargo'))
if not os.environ.get('CARGO_REGISTRY_TOKEN'):
    for name in ('credentials', 'credentials.toml'):
        path = home/name
        if path.is_file() and tomllib.loads(path.read_text()).get('registry', {}).get('token'):
            break
    else:
        raise SystemExit('release: run cargo login or set CARGO_REGISTRY_TOKEN for crates.io')
PY
npm whoami --registry="$npm_registry" >/dev/null || fail 'Run npm login for registry.npmjs.org.'
if [[ $mode == publish-only ]]; then
    git fetch origin "refs/tags/$tag:refs/tags/$tag"
    [[ $(git cat-file -t "refs/tags/$tag") == tag ]] || fail 'Expected an annotated release tag.'
    ref="refs/tags/$tag^{}"
else
    [[ -z $(git status --porcelain) ]] || fail 'Working tree must be clean, including untracked files.'
    [[ $(git symbolic-ref --short HEAD) == main ]] || fail 'Release from main.'
    git fetch origin main --tags
    [[ $(git rev-parse HEAD) == $(git rev-parse origin/main) ]] || fail 'Local main must match origin/main.'
    if git show-ref --verify --quiet "refs/tags/$tag"; then fail "Tag $tag exists."; fi
    ref=HEAD
fi
base=$(git rev-parse "$ref")
tmp=$(mktemp -d)
tmp=$(cd "$tmp" && pwd -P)
cleanup() {
    cd "$root"
    if [[ -d $tmp/src ]]; then git worktree remove --force "$tmp/src"; fi
    rm -rf "$tmp"
}
trap cleanup EXIT
git worktree add --detach "$tmp/src" "$base"
cd "$tmp/src"
crates=(cbcl-core cbcl-witness-wasm cbcl-witness cbcl-parser cbcl-checkpoint cbcl-cli cbcl-wasm)
excluded=(--exclude cbcl-erl --exclude cbcl-ffi --exclude cbcl-quorum-e2e)
files=(Cargo.toml Cargo.lock js/package.json js/package-lock.json CHANGELOG.md)
if [[ $mode != publish-only ]]; then
    "$python" - "$version" <<'PY'
import datetime, pathlib, re, sys, tomllib
version = sys.argv[1]
root = pathlib.Path('Cargo.toml')
workspace = tomllib.loads(root.read_text())['workspace']
old = workspace['package']['version']
if tuple(map(int, version.split('.'))) <= tuple(map(int, old.split('.'))):
    sys.exit('release: version must increase')
text = root.read_text().replace(f'[workspace.package]\nversion = "{old}"', f'[workspace.package]\nversion = "{version}"')
for name, dep in workspace['dependencies'].items():
    if isinstance(dep, dict) and 'path' in dep:
        pattern = rf'(?m)^({re.escape(name)} = \{{[^}}\n]*?version = ")={re.escape(old)}"'
        text, count = re.subn(pattern, lambda m: m[1] + '=' + version + '"', text)
        if count != 1:
            sys.exit(f'release: expected an exact workspace pin for {name}')
root.write_text(text)
guide = pathlib.Path('docs/guide')
for source in [*guide.glob('*.md'), guide / '.zetl/themes/cbcl/base.html']:
    content = source.read_text()
    updated = re.sub(r'(?<![0-9.])' + re.escape(old) + r'(?![0-9]|\.[0-9])', version, content)
    if updated != content:
        source.write_text(updated)
p = pathlib.Path('CHANGELOG.md')
text = p.read_text()
schedule = re.search(r'^## Unreleased\n<!-- Planned release: ([0-9.]+) on ([0-9-]+) -->$', text, re.M)
day = datetime.date.today()
if schedule:
    if schedule[1] != version:
        sys.exit(f'release: changelog schedules {schedule[1]}, requested {version}')
    day = datetime.date.fromisoformat(schedule[2])
    text = text.replace(schedule[0], '## Unreleased', 1)
text, count = re.subn(r'^## Unreleased$', f'## Unreleased\n\n## [{version}] — {day}', text, flags=re.M)
if count != 1:
    sys.exit('release: expected one Unreleased heading')
p.write_text(text)
PY
    while IFS= read -r path; do files+=("$path"); done < <(git diff --name-only -- docs)
    (cd js && npm version "$version" --no-git-tag-version --ignore-scripts)
    cargo metadata --format-version 1 >/dev/null
fi
[[ $(node -p "require('./js/package.json').version") == "$version" ]] || fail 'npm version does not match tag.'
cargo metadata --locked --no-deps --format-version 1 | python3 -c '
import json,sys
packages = [p for p in json.load(sys.stdin)["packages"] if p["publish"] != []]
assert sorted(p["name"] for p in packages) == sorted(sys.argv[2:])
assert all(p["version"] == sys.argv[1] for p in packages)
' "$version" "${crates[@]}"
# Query public indexes anonymously. Only HTTP 404 or a valid response lacking
# the exact version means missing. Network and malformed responses stop uploads.
status_of() {
    local pkg=$1 url code
    if [[ $pkg == npm ]]; then url="$npm_registry/@anuna%2fcbcl/$version"
    else url="https://index.crates.io/cb/cl/$pkg"; fi
    code=$(curl --silent --show-error --retry 3 --output "$tmp/status" --write-out '%{http_code}' "$url") || return 1
    case $code in
        404) echo missing ;;
        200) python3 - "$tmp/status" "$pkg" "$version" <<'PY'
import json, pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
if sys.argv[2] == 'npm':
    assert json.loads(text)['version'] == sys.argv[3]
    print('published')
else:
    versions = [json.loads(line)['vers'] for line in text.splitlines()]
    assert versions
    print('published' if sys.argv[3] in versions else 'missing')
PY
        ;;
        *) echo "Registry returned HTTP $code for $pkg" >&2; return 1 ;;
    esac
}
if [[ $mode != publish-only ]]; then
    for pkg in "${crates[@]}" npm; do
        state=$(status_of "$pkg") || fail "Unable to check $pkg."
        [[ $state == missing ]] || fail "$pkg $version already exists."
    done
    make check
    make proof
    cargo package --workspace "${excluded[@]}" --list --locked --allow-dirty >"$tmp/contents"
    if grep -E '(^|/)(erl_crash\.dump|test-vectors|\.claude)(/|$)' "$tmp/contents"; then fail 'Unexpected crate contents.'; fi
    grep -Fxq src/checkpoint.cbcl "$tmp/contents" || fail 'Missing packaged checkpoint dialect.'
    cargo publish --workspace "${excluded[@]}" --registry crates-io --dry-run --locked --allow-dirty
    # cbindgen invokes Cargo metadata itself. Give that nested Cargo process
    # the verified dependency archives while the new versions are still local.
    cargo package -p cbcl-ffi -p cbcl-core -p cbcl-witness-wasm -p cbcl-witness -p cbcl-parser --no-verify --allow-dirty --locked
    target=$(cargo metadata --locked --no-deps --format-version 1 | "$python" -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')
    mkdir -p "$tmp/ffi/.cargo"
    for pkg in cbcl-core cbcl-witness-wasm cbcl-witness cbcl-parser cbcl-ffi; do
        tar -xf "$target/package/$pkg-$version.crate" -C "$tmp/ffi"
    done
    cat >"$tmp/ffi/.cargo/config.toml" <<EOF
[patch.crates-io]
cbcl-core = { path = "cbcl-core-$version" }
cbcl-witness-wasm = { path = "cbcl-witness-wasm-$version" }
cbcl-witness = { path = "cbcl-witness-$version" }
cbcl-parser = { path = "cbcl-parser-$version" }
EOF
    (cd "$tmp/ffi/cbcl-ffi-$version" && CARGO_TARGET_DIR="$target" cargo build)
fi
tarball="$tmp/anuna-cbcl-$version.tgz"
pack_sdk() (
    cd js
    [[ $(node -p "require('./package.json').name") == @anuna/cbcl ]] || fail 'Expected scoped npm package @anuna/cbcl.'
    npm ci
    npm run build:wasm
    npm test
    npm pack --dry-run
    npm pack --pack-destination "$tmp"
    mkdir "$tmp/consumer"
    cd "$tmp/consumer"
    npm install --no-audit --no-fund "$tarball"
    node node_modules/@anuna/cbcl/examples/lunch-vote.mjs
)
if [[ $mode != publish-only ]]; then pack_sdk; fi
if [[ $mode == dry-run ]]; then echo "Rehearsal passed for $tag."; exit 0; fi
if [[ $mode == release ]]; then
    cd "$root"
    [[ $(git rev-parse HEAD) == "$base" && $(git symbolic-ref --short HEAD) == main && -z $(git status --porcelain) ]] || fail 'Checkout changed during preflight.'
    for file in "${files[@]}"; do cp "$tmp/src/$file" "$file"; done
    git add -- "${files[@]}"
    git commit -m "chore: release $tag"
    git tag -a "$tag" -m "Release $version"
    git push --atomic origin main "refs/tags/$tag"
fi
cd "$tmp/src"
report_failure() {
    trap - ERR
    echo "Publication interrupted. Registry status for $version:" >&2
    for pkg in "${crates[@]}" npm; do
        state=$(status_of "$pkg") || state=unknown
        printf '  %s: %s\n' "$pkg" "$state" >&2
    done
    echo "Resume: ./release.sh --publish-only $version" >&2
    exit 1
}
trap report_failure ERR
# Package clean sources at the immutable release commit, including on resume.
git checkout --quiet --force --detach "refs/tags/$tag"
missing=0
for pkg in "${crates[@]}"; do
    state=$(status_of "$pkg")
    if [[ $state == published ]]; then excluded+=(--exclude "$pkg"); else missing=$((missing+1)); fi
done
if ((missing)); then
    cargo publish --workspace "${excluded[@]}" --registry crates-io --locked
fi
state=$(status_of npm)
if [[ $state == missing ]]; then
    if [[ $mode == publish-only ]]; then
        # The original v0.3.0 tag predates npm's rejection of the bare name.
        # Build its replacement SDK from the reviewed rename commit.
        if [[ $version == 0.3.0 ]]; then
            git checkout --quiet --detach 0cf483da33b06e242f46083ef1d9871735723bb0
        fi
        pack_sdk
    fi
    npm publish "$tarball" --access public --registry="$npm_registry"
fi
printf 'Released %s. https://github.com/anuna-research/cbcl-rs/releases/tag/%s\n' "$tag" "$tag"
