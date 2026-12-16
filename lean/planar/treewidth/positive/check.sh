#!/bin/sh
set -eu
cd "$(dirname "$0")"
leanbin=${LEAN_BIN:-lean}
"$leanbin" --version | grep -F 'version 4.35.0'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out"
for m in Base Distance Joined PlanarWidth WidthExamples UnitBase UnitXor UnitDataLinks PlanarWidthLift UnitWidthLiftData UnitWidthLiftChunk UnitWidthEdges0 UnitWidthEdges1 UnitWidthEdges2 UnitWidthEdges3 UnitWidthEdges4 UnitWidthEdges5 UnitWidthEdges6 UnitWidthEdges7 UnitWidthSlots0 UnitWidthSlots1 UnitWidthSlots2 UnitWidthSlots3 UnitWidthSlots4 UnitWidthEdgesAll UnitWidthSlotsAll UnitWidthLiftBase UnitWidthLiftMinor UnitWidthLiftExact UnitDataDemands UnitFastProgram0 UnitFastProgram1 UnitFastProgram2 UnitFastProgram3 UnitFastProgram4 UnitFastProgram5 UnitFastProgram6 UnitFastProgram7 UnitFastProgram8 UnitFastProgram9 UnitFastProgram10 UnitDataProgram UnitDrawing UnitDistance UnitAmounts UnitRouting UnitMatching UnitStrict UnitDataPotentials UnitDataMatching UnitDataData UnitCertCode UnitCertTerminals UnitSigned UnitSignedRows0 UnitSignedRows1 UnitSignedRows2 UnitSignedRows3 UnitSignedRows4 UnitSignedRows5 UnitSignedRows6 UnitSignedData UnitSignedCertificate UnitPriceProof Unit374Positive PlanarRotation UnitRotationData UnitRotationEdge0 UnitRotationEdge1 UnitRotationEdge2 UnitRotationEdge3 UnitRotationEdge4 UnitRotationEdge5 UnitRotationEdge6 UnitRotationEdge7 UnitRotationEdge8 UnitRotationEdgeAll UnitRotationVertex0 UnitRotationVertex1 UnitRotationVertex2 UnitRotationVertex3 UnitRotationVertex4 UnitRotationVertexAll UnitRotationFace0 UnitRotationFace1 UnitRotationFace2 UnitRotationFace3 UnitRotationFace4 UnitRotationFaceAll UnitRotationDart0 UnitRotationDart1 UnitRotationDart2 UnitRotationDart3 UnitRotationDart4 UnitRotationDart5 UnitRotationDart6 UnitRotationDart7 UnitRotationDart8 UnitRotationDart9 UnitRotationDart10 UnitRotationDart11 UnitRotationDart12 UnitRotationDart13 UnitRotationDart14 UnitRotationDartAll UnitRotationTree0 UnitRotationTree1 UnitRotationTree2 UnitRotationTree3 UnitRotationTree4 UnitRotationTreeAll UnitRotationExact PlanarRotationSemantics UnitStructuralCertificate Unit374PlanarPositive UnitMatchBridge UnitFlowShape0 UnitFlowShape1 UnitFlowShape2 UnitFlowShape3 UnitFlowShape4 UnitFlowShapeAll UnitFlowIndices UnitFlowLoads UnitFlowKeys UnitFlowRoster UnitFlowDemand Unit374Primal; do
  echo "Checking $m.lean"
  set --
  case "$m" in
    PlanarWidth|PlanarWidthLift|UnitWidth*|PlanarRotation*|UnitRotation*|UnitStructuralCertificate) set -- -M 850 ;;
  esac
  "$leanbin" -t 0 -j 1 "$@" -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
