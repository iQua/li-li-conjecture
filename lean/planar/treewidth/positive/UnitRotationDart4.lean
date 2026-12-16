import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock20 : ∀ i : Fin 16, i.val + 320 < 1148 → actualRotation.checksDart (i.val + 320) = true := by decide

theorem rotationDartBlock21 : ∀ i : Fin 16, i.val + 336 < 1148 → actualRotation.checksDart (i.val + 336) = true := by decide

theorem rotationDartBlock22 : ∀ i : Fin 16, i.val + 352 < 1148 → actualRotation.checksDart (i.val + 352) = true := by decide

theorem rotationDartBlock23 : ∀ i : Fin 16, i.val + 368 < 1148 → actualRotation.checksDart (i.val + 368) = true := by decide

theorem rotationDartBlock24 : ∀ i : Fin 16, i.val + 384 < 1148 → actualRotation.checksDart (i.val + 384) = true := by decide
end ThreeFansUnit.Bipartite374

