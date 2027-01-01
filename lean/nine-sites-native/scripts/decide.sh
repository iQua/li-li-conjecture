#!/usr/bin/env bash
# Evaluate the decisions, all of them or the ones named, and replay each with leanchecker.
# Usage: decide.sh [-j THREADS] [MODULE ...]
# The input files must be in checks/inputs (see pack.py). Without -j, Lean uses all processors.
# Logs go to logs/.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/common.sh
threads=()
if [[ ${1:-} == -j ]]; then threads=(-j "$2"); shift 2; fi
if [[ $# -eq 0 ]]; then set -- "${decisions[@]}"; fi
for m in "$@"; do
  case " ${decisions[*]} " in *" $m "*) ;; *) echo "Unknown decision $m" >&2; exit 2 ;; esac
done

mkdir -p logs
(cd checks/inputs && verify ../../runs/inputs.sha256) > logs/inputs.txt
lake build > logs/checks.log 2>&1 || { tail -24 logs/checks.log >&2; exit 1; }
for m in "$@"; do
  /usr/bin/time -p lake lean "checks/$m.lean" -- ${threads[@]+"${threads[@]}"} -o "$built/$m.new" \
    > "logs/$m.log" 2>&1 || { tail -24 "logs/$m.log" >&2; exit 1; }
  mv "$built/$m.new" "$built/$m.olean"
  lake env leanchecker -v "$m" > "logs/$m.kernel" 2>&1 || { tail -24 "logs/$m.kernel" >&2; exit 1; }
  grep -qx "replaying $m" "logs/$m.kernel"
  echo "$m $(awk '$1 == "real" {print $2}' "logs/$m.log") s"
done
