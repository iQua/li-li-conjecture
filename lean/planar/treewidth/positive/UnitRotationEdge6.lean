import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock24 : ∀ i : Fin 16, i.val + 384 < 574 → actualRotation.checksEdge (i.val + 384) = true := by decide

theorem rotationEdgeBlock25 : ∀ i : Fin 16, i.val + 400 < 574 → actualRotation.checksEdge (i.val + 400) = true := by decide

theorem rotationEdgeBlock26 : ∀ i : Fin 16, i.val + 416 < 574 → actualRotation.checksEdge (i.val + 416) = true := by decide

theorem rotationEdgeBlock27 : ∀ i : Fin 16, i.val + 432 < 574 → actualRotation.checksEdge (i.val + 432) = true := by decide
end ThreeFansUnit.Bipartite374

