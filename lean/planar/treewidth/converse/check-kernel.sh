#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
cd "$here"
for unit in \
  BagRoot BagCongruence RootPrefix BagOrder AxisIso ZipBag \
  GluePath SupportGlue PolynomialGlue SubspaceDistance CoordinateGlue EmbeddingCompletion \
  LiteralGluing BinaryBanks FinAxes AllFromBanks TreeDecomposition \
  WeightedGraphDistance GeodesicBagAdapter NumberedCertificate RootedGeometryAdapter DecompEmbedding \
  TensorBudget CausalTape DecodeSpan ScalarExtension \
  FiniteRoutingSeparation RealPriceExtension IntegerPriceExtension TollToMixture \
  FiniteGraphRouting CodedToRouting LiteralAppendixA \
  Components ComponentRestriction DisconnectedConverse WidthTwoGeneral \
  RoutingRates WidthTwoRateTheorem
do
  printf 'Checking %s\n' "$unit"
  "${LEAN_BIN:-lean}" -t 0 -j 1 -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
printf 'Appendix A general width-two linear-coding converse and rate theorem: PASS\n'
