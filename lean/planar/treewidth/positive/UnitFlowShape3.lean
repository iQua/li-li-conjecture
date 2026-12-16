import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem flowShape12 : ((data.matching.drop 192).take 16).all validPathShape = true := by decide +kernel

theorem flowShape13 : ((data.matching.drop 208).take 16).all validPathShape = true := by decide +kernel

theorem flowShape14 : ((data.matching.drop 224).take 16).all validPathShape = true := by decide +kernel

theorem flowShape15 : ((data.matching.drop 240).take 16).all validPathShape = true := by decide +kernel
end ThreeFansUnit.Bipartite374
