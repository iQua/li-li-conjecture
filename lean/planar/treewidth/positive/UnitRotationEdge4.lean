import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock16 : ∀ i : Fin 16, i.val + 256 < 574 → actualRotation.checksEdge (i.val + 256) = true := by decide

theorem rotationEdgeBlock17 : ∀ i : Fin 16, i.val + 272 < 574 → actualRotation.checksEdge (i.val + 272) = true := by decide

theorem rotationEdgeBlock18 : ∀ i : Fin 16, i.val + 288 < 574 → actualRotation.checksEdge (i.val + 288) = true := by decide

theorem rotationEdgeBlock19 : ∀ i : Fin 16, i.val + 304 < 574 → actualRotation.checksEdge (i.val + 304) = true := by decide
end ThreeFansUnit.Bipartite374

