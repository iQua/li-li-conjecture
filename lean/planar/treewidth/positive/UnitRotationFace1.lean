import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationFaceBlock3 : ∀ i : Fin 16, i.val + 48 < 202 → actualRotation.checksFace (i.val + 48) = true := by decide

theorem rotationFaceBlock4 : ∀ i : Fin 16, i.val + 64 < 202 → actualRotation.checksFace (i.val + 64) = true := by decide

theorem rotationFaceBlock5 : ∀ i : Fin 16, i.val + 80 < 202 → actualRotation.checksFace (i.val + 80) = true := by decide
end ThreeFansUnit.Bipartite374

