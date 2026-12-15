#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
if [[ "$lean_bin" == */* ]]; then
  lean_bin="$(cd "$(dirname "$lean_bin")" && pwd)/$(basename "$lean_bin")"
fi
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir"
"$lean_bin" --version
for module in Code15Kernel Code15Locality FifteenSchedule Routing15 Routing15Primal FifteenBridge FifteenKernel; do
    printf '\n--- %s ---\n' "$module"
    "$lean_bin" -j 1 -s 16384 -t 0 -o "$build_dir/$module.olean" "$module.lean"
done
