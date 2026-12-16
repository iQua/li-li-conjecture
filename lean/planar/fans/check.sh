#!/bin/sh
# Run with "sh check.sh" in this directory. Keep the source tree clean.
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
for f in Base Xor Drawing Distance Amounts Routing Matching Cut Strict Instance Joined
do
  printf 'Checking %s.lean\n' "$f"
  lean -j 1 -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
done
