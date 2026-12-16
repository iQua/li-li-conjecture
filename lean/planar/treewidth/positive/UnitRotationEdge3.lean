import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock12 : ∀ i : Fin 16, i.val + 192 < 574 → actualRotation.checksEdge (i.val + 192) = true := by decide

theorem rotationEdgeBlock13 : ∀ i : Fin 16, i.val + 208 < 574 → actualRotation.checksEdge (i.val + 208) = true := by decide

theorem rotationEdgeBlock14 : ∀ i : Fin 16, i.val + 224 < 574 → actualRotation.checksEdge (i.val + 224) = true := by decide

theorem rotationEdgeBlock15 : ∀ i : Fin 16, i.val + 240 < 574 → actualRotation.checksEdge (i.val + 240) = true := by decide
end ThreeFansUnit.Bipartite374

