import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock25 : ∀ i : Fin 16, i.val + 400 < 1148 → actualRotation.checksDart (i.val + 400) = true := by decide

theorem rotationDartBlock26 : ∀ i : Fin 16, i.val + 416 < 1148 → actualRotation.checksDart (i.val + 416) = true := by decide

theorem rotationDartBlock27 : ∀ i : Fin 16, i.val + 432 < 1148 → actualRotation.checksDart (i.val + 432) = true := by decide

theorem rotationDartBlock28 : ∀ i : Fin 16, i.val + 448 < 1148 → actualRotation.checksDart (i.val + 448) = true := by decide

theorem rotationDartBlock29 : ∀ i : Fin 16, i.val + 464 < 1148 → actualRotation.checksDart (i.val + 464) = true := by decide
end ThreeFansUnit.Bipartite374

