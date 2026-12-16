import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationTreeBlock5 : ∀ i : Fin 16, i.val + 80 < 374 → actualRotation.checksTree (i.val + 80) = true := by decide

theorem rotationTreeBlock6 : ∀ i : Fin 16, i.val + 96 < 374 → actualRotation.checksTree (i.val + 96) = true := by decide

theorem rotationTreeBlock7 : ∀ i : Fin 16, i.val + 112 < 374 → actualRotation.checksTree (i.val + 112) = true := by decide

theorem rotationTreeBlock8 : ∀ i : Fin 16, i.val + 128 < 374 → actualRotation.checksTree (i.val + 128) = true := by decide

theorem rotationTreeBlock9 : ∀ i : Fin 16, i.val + 144 < 374 → actualRotation.checksTree (i.val + 144) = true := by decide
end ThreeFansUnit.Bipartite374

