import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock60 : ∀ i : Fin 16, i.val + 960 < 1148 → actualRotation.checksDart (i.val + 960) = true := by decide

theorem rotationDartBlock61 : ∀ i : Fin 16, i.val + 976 < 1148 → actualRotation.checksDart (i.val + 976) = true := by decide

theorem rotationDartBlock62 : ∀ i : Fin 16, i.val + 992 < 1148 → actualRotation.checksDart (i.val + 992) = true := by decide

theorem rotationDartBlock63 : ∀ i : Fin 16, i.val + 1008 < 1148 → actualRotation.checksDart (i.val + 1008) = true := by decide

theorem rotationDartBlock64 : ∀ i : Fin 16, i.val + 1024 < 1148 → actualRotation.checksDart (i.val + 1024) = true := by decide
end ThreeFansUnit.Bipartite374

