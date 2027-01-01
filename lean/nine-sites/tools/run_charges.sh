#!/bin/bash
# Check the charges of all certificates (the constant two of the success bound).
# Usage: run_charges.sh prices.bin path/to/lower_bound/metric9 scratch [jobs]
# prices.bin holds 7,254,923 tables of 36 bytes each. Its digest is in runs/sha256.txt. The other two
# tables of tables.bin are those in extensions/added.json.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
prices=$1; data=$2; scratch=$3; jobs=${4:-4}
run="$here/.lake/build/bin/ninecharge"
unset PYTHONOPTIMIZE
mkdir -p "$scratch"
# The table file must be the recorded one, and no stream may be missing.
streams=()
rests=()
for ((lo=0; lo<7254923; lo+=250000)); do
  printf -v stem '%08d' "$lo"
  path="$data/weights/$stem.pay.gz"
  [[ -s "$path" ]] || { echo "Missing stream $path" >&2; exit 1; }
  streams+=("$path")
  rests+=("$scratch/$stem.rest")
done
rm -f "${rests[@]}"
python3 "$here/tools/general_to_text.py" "$scratch/general.txt" "$data"/weights/*.extra.json.gz
"$run" --general "$scratch/general.txt"
"$run" --signed "$scratch/general.txt.signed"
python3 "$here/tools/supplement.py" --charges "$prices" "$data" "$scratch"
one() {
  s=$(basename "$1" .pay.gz); a=$((10#$s)); b=$((a + 250000)); if ((b > 7254923)); then b=7254923; fi
  gunzip -c "$1" > "$2/$s.pay"
  "$3" "$4" "$2/$s.pay" $a $b "$2/$s.rest"
  rm "$2/$s.pay"
}
export -f one
printf '%s\0' "${streams[@]}" | xargs -0 -P "$jobs" -I{} bash -ec 'one "$@"' _ {} "$scratch" "$run" "$prices"
python3 "$here/tools/coverage.py" "$scratch/general.txt" "${rests[@]}"
