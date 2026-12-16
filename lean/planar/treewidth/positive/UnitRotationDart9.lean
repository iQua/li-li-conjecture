import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock45 : ∀ i : Fin 16, i.val + 720 < 1148 → actualRotation.checksDart (i.val + 720) = true := by decide

theorem rotationDartBlock46 : ∀ i : Fin 16, i.val + 736 < 1148 → actualRotation.checksDart (i.val + 736) = true := by decide

theorem rotationDartBlock47 : ∀ i : Fin 16, i.val + 752 < 1148 → actualRotation.checksDart (i.val + 752) = true := by decide

theorem rotationDartBlock48 : ∀ i : Fin 16, i.val + 768 < 1148 → actualRotation.checksDart (i.val + 768) = true := by decide

theorem rotationDartBlock49 : ∀ i : Fin 16, i.val + 784 < 1148 → actualRotation.checksDart (i.val + 784) = true := by decide
end ThreeFansUnit.Bipartite374

