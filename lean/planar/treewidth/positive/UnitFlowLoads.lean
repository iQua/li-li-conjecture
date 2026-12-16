import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem checkedLedgerWires : (tally traffic).toList.all (fun q => decide (q.2 ≤ data.cost)) = true := by decide +kernel
#print axioms checkedLedgerWires
end ThreeFansUnit.Bipartite374
