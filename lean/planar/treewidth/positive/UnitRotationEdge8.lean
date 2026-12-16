import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock32 : ∀ i : Fin 16, i.val + 512 < 574 → actualRotation.checksEdge (i.val + 512) = true := by decide

theorem rotationEdgeBlock33 : ∀ i : Fin 16, i.val + 528 < 574 → actualRotation.checksEdge (i.val + 528) = true := by decide

theorem rotationEdgeBlock34 : ∀ i : Fin 16, i.val + 544 < 574 → actualRotation.checksEdge (i.val + 544) = true := by decide

theorem rotationEdgeBlock35 : ∀ i : Fin 16, i.val + 560 < 574 → actualRotation.checksEdge (i.val + 560) = true := by decide
end ThreeFansUnit.Bipartite374

