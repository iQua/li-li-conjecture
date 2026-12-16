import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationTreeBlock10 : ∀ i : Fin 16, i.val + 160 < 374 → actualRotation.checksTree (i.val + 160) = true := by decide

theorem rotationTreeBlock11 : ∀ i : Fin 16, i.val + 176 < 374 → actualRotation.checksTree (i.val + 176) = true := by decide

theorem rotationTreeBlock12 : ∀ i : Fin 16, i.val + 192 < 374 → actualRotation.checksTree (i.val + 192) = true := by decide

theorem rotationTreeBlock13 : ∀ i : Fin 16, i.val + 208 < 374 → actualRotation.checksTree (i.val + 208) = true := by decide

theorem rotationTreeBlock14 : ∀ i : Fin 16, i.val + 224 < 374 → actualRotation.checksTree (i.val + 224) = true := by decide
end ThreeFansUnit.Bipartite374

