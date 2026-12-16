import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationFaceBlock9 : ∀ i : Fin 16, i.val + 144 < 202 → actualRotation.checksFace (i.val + 144) = true := by decide

theorem rotationFaceBlock10 : ∀ i : Fin 16, i.val + 160 < 202 → actualRotation.checksFace (i.val + 160) = true := by decide

theorem rotationFaceBlock11 : ∀ i : Fin 16, i.val + 176 < 202 → actualRotation.checksFace (i.val + 176) = true := by decide
end ThreeFansUnit.Bipartite374

