import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock40 : ∀ i : Fin 16, i.val + 640 < 1148 → actualRotation.checksDart (i.val + 640) = true := by decide

theorem rotationDartBlock41 : ∀ i : Fin 16, i.val + 656 < 1148 → actualRotation.checksDart (i.val + 656) = true := by decide

theorem rotationDartBlock42 : ∀ i : Fin 16, i.val + 672 < 1148 → actualRotation.checksDart (i.val + 672) = true := by decide

theorem rotationDartBlock43 : ∀ i : Fin 16, i.val + 688 < 1148 → actualRotation.checksDart (i.val + 688) = true := by decide

theorem rotationDartBlock44 : ∀ i : Fin 16, i.val + 704 < 1148 → actualRotation.checksDart (i.val + 704) = true := by decide
end ThreeFansUnit.Bipartite374

