#!/usr/bin/env bash
# Prove the theorems from the decisions, then run audit.sh.
# Usage: link.sh
# ../nine-sites must have been built, and decide.sh must have finished for every decision.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/common.sh
mkdir -p logs "$linked"
for m in "${checks[@]}"; do lake build "+$m:olean" > "logs/$m.log" 2>&1 || { tail -24 "logs/$m.log" >&2; exit 1; }; done
for m in "${decisions[@]}"; do [[ -s "$built/$m.olean" ]] || { echo "Missing decision $m" >&2; exit 1; }; done
set_path
for m in "${proofs[@]}"; do
  echo "Checking $m"
  lean -j1 -s 65536 -o "$linked/$m.olean" "proofs/$m.lean" > "logs/$m.log" 2>&1 || { cat "logs/$m.log" >&2; exit 1; }
done
bash scripts/audit.sh
