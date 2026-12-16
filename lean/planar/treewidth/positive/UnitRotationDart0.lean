import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock0 : ∀ i : Fin 16, i.val + 0 < 1148 → actualRotation.checksDart (i.val + 0) = true := by decide

theorem rotationDartBlock1 : ∀ i : Fin 16, i.val + 16 < 1148 → actualRotation.checksDart (i.val + 16) = true := by decide

theorem rotationDartBlock2 : ∀ i : Fin 16, i.val + 32 < 1148 → actualRotation.checksDart (i.val + 32) = true := by decide

theorem rotationDartBlock3 : ∀ i : Fin 16, i.val + 48 < 1148 → actualRotation.checksDart (i.val + 48) = true := by decide

theorem rotationDartBlock4 : ∀ i : Fin 16, i.val + 64 < 1148 → actualRotation.checksDart (i.val + 64) = true := by decide
end ThreeFansUnit.Bipartite374

