#!/bin/bash
# Run the verified programs that establish `Topo.Runs`, except for the price certificates.
# Usage: run_completeness.sh points.txt removal tables.bin out [jobs]
#   points.txt  the 1,056,368 orbits, one line `incidence a_1 ... a_36 | d` after two header lines
#   removal     directory with rm1.out, rm3.out, ... with the hints for the removals
#   tables.bin  prices.bin followed by the two supplementary tables, 36 bytes for each table
#   out         results. Finished blocks are skipped, so the script can be started again.
# The points of tools/hard.txt are visited with ninequick, one after another, with all jobs as threads.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
bin=$here/.lake/build/bin
points=$(realpath "$1")
removal=$(realpath "$2")
tables=$(realpath "$3")
hard=$here/tools/hard.txt
export bin points removal tables hard
mkdir -p "$4"/{visit,remove,extract}
cd "$4"
jobs=${5:-4}
removed=(1 3 2 9 10 11 190 191)

# Never combine completed blocks from different inputs or checker builds.
files=("$points" "$tables" "$hard" "$bin"/{ninestart,ninevisit,ninequick,nineremove,nineextract})
for u in "${removed[@]}"; do files+=("$removal/rm$u.out"); done
python3 "$here/tools/bind_inputs.py" completeness "${files[@]}"


"$bin/ninestart" "$points" 4 > start.txt
n=$(awk '{print $2}' start.txt)
run() {
  local f=$1.out
  shift
  if [[ ! -f "$f" ]]; then
    "$@" > "$f.tmp" && mv "$f.tmp" "$f"
  fi
}
# Pass only the task type and integer bounds through xargs. All file names
# stay quoted even when a checkout or scratch directory contains spaces.
block() {
  local kind=$1 a=$2 b=$3
  case $kind in
    orbits)  run "remove/orbits_$a" "$bin/nineremove" "$points" "$a" "$removal/rm$a.out" orbits ;;
    parts)   run "remove/${a}_$b" "$bin/nineremove" "$points" "$a" "$removal/rm$a.out" parts "$b" "$((b + 400))" ;;
    visit)   run "visit/$a" "$bin/ninevisit" "$points" range "$a" "$b" "$hard" ;;
    extract) run "extract/$a" "$bin/nineextract" "$points" "$tables" "$a" "$b" ;;
    *) return 2 ;;
  esac
}
export -f run block
{
  for u in "${removed[@]}"; do
    echo orbits "$u" 0
    m=$(grep -c '^X' "$removal/rm$u.out")
    for ((a = 0; a < m; a += 400)); do
      echo parts "$u" "$a"
    done
  done
  for ((a = 0; a < n; a += 5000)); do
    echo visit "$a" "$((a + 5000 < n ? a + 5000 : n))"
  done
  for ((a = 0; a < n; a += 20000)); do
    echo extract "$a" "$((a + 20000 < n ? a + 20000 : n))"
  done
} | xargs -P "$jobs" -n 3 bash -ec 'block "$@"' _
# the largest points
export LEAN_NUM_THREADS=$jobs
grep -vwE '0|1|2|3|9|10|11|190|191' "$hard" | sort -n | while read -r i; do
  run visit/hard_$i "$bin/ninequick" "$points" $i < /dev/null
done
python3 "$here/tools/check_runs.py" .
