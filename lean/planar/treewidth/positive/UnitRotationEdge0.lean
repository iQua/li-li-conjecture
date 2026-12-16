import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock0 : ∀ i : Fin 16, i.val + 0 < 574 → actualRotation.checksEdge (i.val + 0) = true := by decide

theorem rotationEdgeBlock1 : ∀ i : Fin 16, i.val + 16 < 574 → actualRotation.checksEdge (i.val + 16) = true := by decide

theorem rotationEdgeBlock2 : ∀ i : Fin 16, i.val + 32 < 574 → actualRotation.checksEdge (i.val + 32) = true := by decide

theorem rotationEdgeBlock3 : ∀ i : Fin 16, i.val + 48 < 574 → actualRotation.checksEdge (i.val + 48) = true := by decide
end ThreeFansUnit.Bipartite374

