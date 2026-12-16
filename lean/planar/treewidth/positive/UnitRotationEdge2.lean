import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock8 : ∀ i : Fin 16, i.val + 128 < 574 → actualRotation.checksEdge (i.val + 128) = true := by decide

theorem rotationEdgeBlock9 : ∀ i : Fin 16, i.val + 144 < 574 → actualRotation.checksEdge (i.val + 144) = true := by decide

theorem rotationEdgeBlock10 : ∀ i : Fin 16, i.val + 160 < 574 → actualRotation.checksEdge (i.val + 160) = true := by decide

theorem rotationEdgeBlock11 : ∀ i : Fin 16, i.val + 176 < 574 → actualRotation.checksEdge (i.val + 176) = true := by decide
end ThreeFansUnit.Bipartite374

