import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem slotChunk20 : ∀ i : Fin 16, i.val + 320 < 347 → slotFits (i.val + 320) := by decide

theorem slotChunk21 : ∀ i : Fin 16, i.val + 336 < 347 → slotFits (i.val + 336) := by decide

end ThreeFansUnit.Bipartite374

