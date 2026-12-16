import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem linkChunk5 : ((links.drop 80).take 16).all edgeFits = true := by decide

theorem linkChunk6 : ((links.drop 96).take 16).all edgeFits = true := by decide

theorem linkChunk7 : ((links.drop 112).take 16).all edgeFits = true := by decide

theorem linkChunk8 : ((links.drop 128).take 16).all edgeFits = true := by decide

theorem linkChunk9 : ((links.drop 144).take 16).all edgeFits = true := by decide

end ThreeFansUnit.Bipartite374

