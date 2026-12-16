import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem checkedLedgerDemand : (tally submitted).toList.all (fun q => decide (q.2 = data.paidSlots)) = true := by decide +kernel
#print axioms checkedLedgerDemand
end ThreeFansUnit.Bipartite374
