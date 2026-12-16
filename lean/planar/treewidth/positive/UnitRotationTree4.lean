import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationTreeBlock20 : ∀ i : Fin 16, i.val + 320 < 374 → actualRotation.checksTree (i.val + 320) = true := by decide

theorem rotationTreeBlock21 : ∀ i : Fin 16, i.val + 336 < 374 → actualRotation.checksTree (i.val + 336) = true := by decide

theorem rotationTreeBlock22 : ∀ i : Fin 16, i.val + 352 < 374 → actualRotation.checksTree (i.val + 352) = true := by decide

theorem rotationTreeBlock23 : ∀ i : Fin 16, i.val + 368 < 374 → actualRotation.checksTree (i.val + 368) = true := by decide
end ThreeFansUnit.Bipartite374

