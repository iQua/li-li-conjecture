import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem slotChunk15 : ∀ i : Fin 16, i.val + 240 < 347 → slotFits (i.val + 240) := by decide

theorem slotChunk16 : ∀ i : Fin 16, i.val + 256 < 347 → slotFits (i.val + 256) := by decide

theorem slotChunk17 : ∀ i : Fin 16, i.val + 272 < 347 → slotFits (i.val + 272) := by decide

theorem slotChunk18 : ∀ i : Fin 16, i.val + 288 < 347 → slotFits (i.val + 288) := by decide

theorem slotChunk19 : ∀ i : Fin 16, i.val + 304 < 347 → slotFits (i.val + 304) := by decide

end ThreeFansUnit.Bipartite374

