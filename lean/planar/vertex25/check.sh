#!/bin/sh
set -eu
cd "$(dirname "$0")"
bin=${LEAN_BIN:-lean}
"$bin" --version | grep -F 'version 4.35.0'
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
export LEAN_PATH="$temp"
for module in Base Xor Drawing Distance Amounts Routing GapCore Matching Code25 Witness25 Exact25 Cut Cut25; do
    printf 'Checking %s.lean\n' "$module"
    "$bin" -t 0 -j 1 -DwarningAsError=true -o "$temp/$module.olean" "$module.lean"
done
