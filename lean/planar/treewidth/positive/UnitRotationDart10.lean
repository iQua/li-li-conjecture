import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock50 : ∀ i : Fin 16, i.val + 800 < 1148 → actualRotation.checksDart (i.val + 800) = true := by decide

theorem rotationDartBlock51 : ∀ i : Fin 16, i.val + 816 < 1148 → actualRotation.checksDart (i.val + 816) = true := by decide

theorem rotationDartBlock52 : ∀ i : Fin 16, i.val + 832 < 1148 → actualRotation.checksDart (i.val + 832) = true := by decide

theorem rotationDartBlock53 : ∀ i : Fin 16, i.val + 848 < 1148 → actualRotation.checksDart (i.val + 848) = true := by decide

theorem rotationDartBlock54 : ∀ i : Fin 16, i.val + 864 < 1148 → actualRotation.checksDart (i.val + 864) = true := by decide
end ThreeFansUnit.Bipartite374

