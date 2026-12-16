import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationFaceBlock0 : ∀ i : Fin 16, i.val + 0 < 202 → actualRotation.checksFace (i.val + 0) = true := by decide

theorem rotationFaceBlock1 : ∀ i : Fin 16, i.val + 16 < 202 → actualRotation.checksFace (i.val + 16) = true := by decide

theorem rotationFaceBlock2 : ∀ i : Fin 16, i.val + 32 < 202 → actualRotation.checksFace (i.val + 32) = true := by decide
end ThreeFansUnit.Bipartite374

