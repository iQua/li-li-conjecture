import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem linkChunk15 : ((links.drop 240).take 16).all edgeFits = true := by decide

theorem linkChunk16 : ((links.drop 256).take 16).all edgeFits = true := by decide

theorem linkChunk17 : ((links.drop 272).take 16).all edgeFits = true := by decide

theorem linkChunk18 : ((links.drop 288).take 16).all edgeFits = true := by decide

theorem linkChunk19 : ((links.drop 304).take 16).all edgeFits = true := by decide

end ThreeFansUnit.Bipartite374

