import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem checkedLedgerRoster : (tally submitted).toList.map Prod.fst = data.ids := by decide +kernel
#print axioms checkedLedgerRoster
end ThreeFansUnit.Bipartite374
