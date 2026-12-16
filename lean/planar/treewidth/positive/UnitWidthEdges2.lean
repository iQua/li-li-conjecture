import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem linkChunk10 : ((links.drop 160).take 16).all edgeFits = true := by decide

theorem linkChunk11 : ((links.drop 176).take 16).all edgeFits = true := by decide

theorem linkChunk12 : ((links.drop 192).take 16).all edgeFits = true := by decide

theorem linkChunk13 : ((links.drop 208).take 16).all edgeFits = true := by decide

theorem linkChunk14 : ((links.drop 224).take 16).all edgeFits = true := by decide

end ThreeFansUnit.Bipartite374

