import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationFaceBlock6 : ∀ i : Fin 16, i.val + 96 < 202 → actualRotation.checksFace (i.val + 96) = true := by decide

theorem rotationFaceBlock7 : ∀ i : Fin 16, i.val + 112 < 202 → actualRotation.checksFace (i.val + 112) = true := by decide

theorem rotationFaceBlock8 : ∀ i : Fin 16, i.val + 128 < 202 → actualRotation.checksFace (i.val + 128) = true := by decide
end ThreeFansUnit.Bipartite374

