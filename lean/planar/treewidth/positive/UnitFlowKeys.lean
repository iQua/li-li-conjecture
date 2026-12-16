import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem checkedLedgerKeys : subKeys ((tally traffic).toList.map Prod.fst) graphKeys.toList = true := by decide +kernel
#print axioms checkedLedgerKeys
end ThreeFansUnit.Bipartite374
