import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem checkedEdgeIndices : data.keyList.all (fun k => decide (k.2 < 374)) = true := by decide +kernel
#print axioms checkedEdgeIndices
end ThreeFansUnit.Bipartite374
