#!/bin/bash
# Run the verified checkers on the certificates.
# Usage: run_certificates.sh prices.bin path/to/lower_bound/metric9 scratch [jobs]
# prices.bin holds 7,254,923 tables of 36 bytes each. Its digest is in runs/sha256.txt.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
prices=$1; data=$2; scratch=$3; jobs=${4:-4}
unset PYTHONOPTIMIZE
mkdir -p "$scratch"
# Require the whole partition, including the final short range. A missing
# stream could otherwise omit prices without producing any .rest entries.
streams=()
rests=()
for ((lo=0; lo<7254923; lo+=250000)); do
  printf -v stem '%08d' "$lo"
  path="$data/weights/$stem.pay.gz"
  [[ -s "$path" ]] || { echo "Missing stream $path" >&2; exit 1; }
  streams+=("$path")
  rests+=("$scratch/$stem.rest")
done
python3 "$here/tools/general_to_text.py" "$scratch/general.txt" "$data"/weights/*.extra.json.gz
"$here/.lake/build/bin/ninegeneral" "$scratch/general.txt"
"$here/.lake/build/bin/ninegeneral" --signed "$scratch/general.txt.signed"
one() {
  s=$(basename "$1" .pay.gz); a=$((10#$s)); b=$((a + 250000)); ((b > 7254923)) && b=7254923
  gunzip -c "$1" > "$2/$s.pay"
  "$3/.lake/build/bin/ninecheck" "$4" "$2/$s.pay" "$2/$s.rest" $a $b
}
export -f one
printf '%s\0' "${streams[@]}" | xargs -0 -P "$jobs" -I{} bash -ec 'one "$@"' _ {} "$scratch" "$here" "$prices"
python3 "$here/tools/coverage.py" "$scratch/general.txt" "${rests[@]}"
python3 "$here/tools/supplement.py" "$prices" "$data" "$scratch"
