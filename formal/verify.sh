#!/usr/bin/env bash
# Type-check all sources with Lean 4.19.0 in fresh directories.
# This script was written for this release and has not been run with Lean.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
version=$(lean --version)
echo "$version"
case "$version" in
  *"version 4.19.0,"*) ;;
  *) echo "Lean 4.19.0 is required" >&2; exit 1 ;;
esac
export LEAN_PATH="$out"
check() {
  echo "checking $1/$2.lean"
  lean -j1 -DwarningAsError=true -o "$out/$2.olean" "$1/$2.lean"
}
for module in CardsP Binary; do check rotation "$module"; done
while read -r module; do check partition "$module"; done < partition/ORDER
for module in ValueBridge Bridge; do check bridge "$module"; done
