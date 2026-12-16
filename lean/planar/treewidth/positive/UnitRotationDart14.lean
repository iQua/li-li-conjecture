import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationDartBlock70 : ∀ i : Fin 16, i.val + 1120 < 1148 → actualRotation.checksDart (i.val + 1120) = true := by decide

theorem rotationDartBlock71 : ∀ i : Fin 16, i.val + 1136 < 1148 → actualRotation.checksDart (i.val + 1136) = true := by decide
end ThreeFansUnit.Bipartite374

