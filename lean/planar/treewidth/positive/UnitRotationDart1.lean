import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock5 : ∀ i : Fin 16, i.val + 80 < 1148 → actualRotation.checksDart (i.val + 80) = true := by decide

theorem rotationDartBlock6 : ∀ i : Fin 16, i.val + 96 < 1148 → actualRotation.checksDart (i.val + 96) = true := by decide

theorem rotationDartBlock7 : ∀ i : Fin 16, i.val + 112 < 1148 → actualRotation.checksDart (i.val + 112) = true := by decide

theorem rotationDartBlock8 : ∀ i : Fin 16, i.val + 128 < 1148 → actualRotation.checksDart (i.val + 128) = true := by decide

theorem rotationDartBlock9 : ∀ i : Fin 16, i.val + 144 < 1148 → actualRotation.checksDart (i.val + 144) = true := by decide
end ThreeFansUnit.Bipartite374

