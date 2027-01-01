#!/bin/bash
# Run the verified program that establishes `Topo.Census`: the points of the list lie in different
# orbits, and the sums that give the numbers of vertices and of extreme rays.
# Usage: run_census.sh points.txt out [jobs]
#   points.txt  the 1,056,368 orbits, the same file as for run_completeness.sh
#   out         results. Finished blocks are skipped, so the script can be started again.
# The summary is written to out/census.txt.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
bin=$here/.lake/build/bin/ninecensus
points=$(realpath "$1")
export bin points
mkdir -p "$2/part"; cd "$2"; jobs=${3:-4}
python3 "$here/tools/bind_inputs.py" census "$points" "$bin"
if [[ ! -f distinct.txt ]]; then
  "$bin" "$points" distinct > distinct.tmp
  mv distinct.tmp distinct.txt
fi
n=$(awk '{print $2}' distinct.txt)
one() { # first point, end: the output file appears when the command has finished
  [ -f "part/$1.out" ] || { "$bin" "$points" "$1" "$2" 1000 > "part/$1.tmp" && mv "part/$1.tmp" "part/$1.out"; }
}
export -f one
for ((a = 0; a < n; a += 20000)); do echo "$a $((a + 20000 < n ? a + 20000 : n))"; done |
  xargs -P "$jobs" -L1 bash -c 'one "$0" "$1"'
python3 "$here/tools/check_census.py" . > census.tmp
mv census.tmp census.txt
tail -2 census.txt
