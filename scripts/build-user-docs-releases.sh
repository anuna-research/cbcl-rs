#!/usr/bin/env bash
# Reconstruct earlier guide releases in a clean CI checkout. A release's
# last revision before the next version bump includes post-tag guide edits.
set -euo pipefail
output=$(mkdir -p "$1" && cd "$1" && pwd)
scratch=$(mktemp -d)
cleanup() {
  if [[ -e "$scratch/source/.git" ]]; then
    git worktree remove --force "$scratch/source"
  fi
  rm -rf "$scratch"
}
trap cleanup EXIT

version_at() {
  git show "$1:js/package.json" | python3 -c 'import json, sys; print(json.load(sys.stdin)["version"])'
}

git log --first-parent --reverse --format=%H HEAD -- js/package.json > "$scratch/revisions"
while read -r revision; do
  parent="$revision^1"
  if git cat-file -e "$parent:scripts/build-user-docs.py" 2>/dev/null &&
     [[ "$(version_at "$parent")" != "$(version_at "$revision")" ]]; then
    git worktree add --quiet --detach "$scratch/source" "$parent"
    (cd "$scratch/source" && python3 scripts/build-user-docs.py "$output")
    git worktree remove --force "$scratch/source"
  fi
done < "$scratch/revisions"

python3 scripts/build-user-docs.py "$output"
cp "$output/v$(version_at HEAD)/_headers" "$output/_headers"
