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

compile() {
    printf '\n--- %s ---\n' "$1"
    "$lean_bin" -j 1 -s 32768 -t 0 -o "$build_dir/$1.olean" "$1.lean"
}

"$lean_bin" --version
(cd ../terminal6 && compile SixAmounts)
for module in SubcubicModel SubcubicCode SubcubicSchedule SubcubicProtocol \
              SubcubicRouting SubcubicShape SubcubicUpper SubcubicPacking \
              Subcubic142Data Subcubic344Data Subcubic142Checks Subcubic344Checks \
              SubcubicKernel; do
    compile "$module"
done
