import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock30 : ∀ i : Fin 16, i.val + 480 < 1148 → actualRotation.checksDart (i.val + 480) = true := by decide

theorem rotationDartBlock31 : ∀ i : Fin 16, i.val + 496 < 1148 → actualRotation.checksDart (i.val + 496) = true := by decide

theorem rotationDartBlock32 : ∀ i : Fin 16, i.val + 512 < 1148 → actualRotation.checksDart (i.val + 512) = true := by decide

theorem rotationDartBlock33 : ∀ i : Fin 16, i.val + 528 < 1148 → actualRotation.checksDart (i.val + 528) = true := by decide

theorem rotationDartBlock34 : ∀ i : Fin 16, i.val + 544 < 1148 → actualRotation.checksDart (i.val + 544) = true := by decide
end ThreeFansUnit.Bipartite374

