import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem flowShape8 : ((data.matching.drop 128).take 16).all validPathShape = true := by decide +kernel

theorem flowShape9 : ((data.matching.drop 144).take 16).all validPathShape = true := by decide +kernel

theorem flowShape10 : ((data.matching.drop 160).take 16).all validPathShape = true := by decide +kernel

theorem flowShape11 : ((data.matching.drop 176).take 16).all validPathShape = true := by decide +kernel
end ThreeFansUnit.Bipartite374
