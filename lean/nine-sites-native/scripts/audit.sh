#!/usr/bin/env bash
# Print the axioms of the theorems, compare them with the expected decisions, and replay all modules of
# this directory with leanchecker.
# Usage: audit.sh
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/common.sh
set_path
lean -j1 -s 65536 proofs/Audit.lean > logs/axioms.txt
python3 scripts/audit.py logs/axioms.txt
modules=("${checks[@]}" "${decisions[@]}" "${proofs[@]}")
leanchecker -v "${modules[@]}" > logs/kernel.txt 2>&1 || { tail -24 logs/kernel.txt >&2; exit 1; }
for m in "${modules[@]}"; do grep -qx "replaying $m" logs/kernel.txt; done
echo "leanchecker replayed ${#modules[@]} modules"
