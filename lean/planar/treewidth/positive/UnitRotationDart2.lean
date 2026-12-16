import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock10 : ∀ i : Fin 16, i.val + 160 < 1148 → actualRotation.checksDart (i.val + 160) = true := by decide

theorem rotationDartBlock11 : ∀ i : Fin 16, i.val + 176 < 1148 → actualRotation.checksDart (i.val + 176) = true := by decide

theorem rotationDartBlock12 : ∀ i : Fin 16, i.val + 192 < 1148 → actualRotation.checksDart (i.val + 192) = true := by decide

theorem rotationDartBlock13 : ∀ i : Fin 16, i.val + 208 < 1148 → actualRotation.checksDart (i.val + 208) = true := by decide

theorem rotationDartBlock14 : ∀ i : Fin 16, i.val + 224 < 1148 → actualRotation.checksDart (i.val + 224) = true := by decide
end ThreeFansUnit.Bipartite374

