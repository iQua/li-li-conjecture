import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock15 : ∀ i : Fin 16, i.val + 240 < 1148 → actualRotation.checksDart (i.val + 240) = true := by decide

theorem rotationDartBlock16 : ∀ i : Fin 16, i.val + 256 < 1148 → actualRotation.checksDart (i.val + 256) = true := by decide

theorem rotationDartBlock17 : ∀ i : Fin 16, i.val + 272 < 1148 → actualRotation.checksDart (i.val + 272) = true := by decide

theorem rotationDartBlock18 : ∀ i : Fin 16, i.val + 288 < 1148 → actualRotation.checksDart (i.val + 288) = true := by decide

theorem rotationDartBlock19 : ∀ i : Fin 16, i.val + 304 < 1148 → actualRotation.checksDart (i.val + 304) = true := by decide
end ThreeFansUnit.Bipartite374

