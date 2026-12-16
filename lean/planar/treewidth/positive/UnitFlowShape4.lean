import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem flowShape16 : ((data.matching.drop 256).take 16).all validPathShape = true := by decide +kernel

theorem flowShape17 : ((data.matching.drop 272).take 16).all validPathShape = true := by decide +kernel
end ThreeFansUnit.Bipartite374
