import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationTreeBlock15 : ∀ i : Fin 16, i.val + 240 < 374 → actualRotation.checksTree (i.val + 240) = true := by decide

theorem rotationTreeBlock16 : ∀ i : Fin 16, i.val + 256 < 374 → actualRotation.checksTree (i.val + 256) = true := by decide

theorem rotationTreeBlock17 : ∀ i : Fin 16, i.val + 272 < 374 → actualRotation.checksTree (i.val + 272) = true := by decide

theorem rotationTreeBlock18 : ∀ i : Fin 16, i.val + 288 < 374 → actualRotation.checksTree (i.val + 288) = true := by decide

theorem rotationTreeBlock19 : ∀ i : Fin 16, i.val + 304 < 374 → actualRotation.checksTree (i.val + 304) = true := by decide
end ThreeFansUnit.Bipartite374

