import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationEdgeBlock28 : ∀ i : Fin 16, i.val + 448 < 574 → actualRotation.checksEdge (i.val + 448) = true := by decide

theorem rotationEdgeBlock29 : ∀ i : Fin 16, i.val + 464 < 574 → actualRotation.checksEdge (i.val + 464) = true := by decide

theorem rotationEdgeBlock30 : ∀ i : Fin 16, i.val + 480 < 574 → actualRotation.checksEdge (i.val + 480) = true := by decide

theorem rotationEdgeBlock31 : ∀ i : Fin 16, i.val + 496 < 574 → actualRotation.checksEdge (i.val + 496) = true := by decide
end ThreeFansUnit.Bipartite374

