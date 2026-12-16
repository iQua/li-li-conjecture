import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem flowShape4 : ((data.matching.drop 64).take 16).all validPathShape = true := by decide +kernel

theorem flowShape5 : ((data.matching.drop 80).take 16).all validPathShape = true := by decide +kernel

theorem flowShape6 : ((data.matching.drop 96).take 16).all validPathShape = true := by decide +kernel

theorem flowShape7 : ((data.matching.drop 112).take 16).all validPathShape = true := by decide +kernel
end ThreeFansUnit.Bipartite374
