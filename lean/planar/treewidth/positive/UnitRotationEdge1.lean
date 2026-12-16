import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock4 : ∀ i : Fin 16, i.val + 64 < 574 → actualRotation.checksEdge (i.val + 64) = true := by decide

theorem rotationEdgeBlock5 : ∀ i : Fin 16, i.val + 80 < 574 → actualRotation.checksEdge (i.val + 80) = true := by decide

theorem rotationEdgeBlock6 : ∀ i : Fin 16, i.val + 96 < 574 → actualRotation.checksEdge (i.val + 96) = true := by decide

theorem rotationEdgeBlock7 : ∀ i : Fin 16, i.val + 112 < 574 → actualRotation.checksEdge (i.val + 112) = true := by decide
end ThreeFansUnit.Bipartite374

