import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem flowShape0 : ((data.matching.drop 0).take 16).all validPathShape = true := by decide +kernel

theorem flowShape1 : ((data.matching.drop 16).take 16).all validPathShape = true := by decide +kernel

theorem flowShape2 : ((data.matching.drop 32).take 16).all validPathShape = true := by decide +kernel

theorem flowShape3 : ((data.matching.drop 48).take 16).all validPathShape = true := by decide +kernel
end ThreeFansUnit.Bipartite374
