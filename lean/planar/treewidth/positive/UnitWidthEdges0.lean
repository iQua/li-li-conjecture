import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem linkChunk0 : ((links.drop 0).take 16).all edgeFits = true := by decide

theorem linkChunk1 : ((links.drop 16).take 16).all edgeFits = true := by decide

theorem linkChunk2 : ((links.drop 32).take 16).all edgeFits = true := by decide

theorem linkChunk3 : ((links.drop 48).take 16).all edgeFits = true := by decide

theorem linkChunk4 : ((links.drop 64).take 16).all edgeFits = true := by decide

end ThreeFansUnit.Bipartite374

