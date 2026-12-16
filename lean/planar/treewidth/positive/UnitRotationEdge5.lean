import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock20 : ∀ i : Fin 16, i.val + 320 < 574 → actualRotation.checksEdge (i.val + 320) = true := by decide

theorem rotationEdgeBlock21 : ∀ i : Fin 16, i.val + 336 < 574 → actualRotation.checksEdge (i.val + 336) = true := by decide

theorem rotationEdgeBlock22 : ∀ i : Fin 16, i.val + 352 < 574 → actualRotation.checksEdge (i.val + 352) = true := by decide

theorem rotationEdgeBlock23 : ∀ i : Fin 16, i.val + 368 < 574 → actualRotation.checksEdge (i.val + 368) = true := by decide
end ThreeFansUnit.Bipartite374

