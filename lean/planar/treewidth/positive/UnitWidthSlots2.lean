import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem slotChunk10 : ∀ i : Fin 16, i.val + 160 < 347 → slotFits (i.val + 160) := by decide

theorem slotChunk11 : ∀ i : Fin 16, i.val + 176 < 347 → slotFits (i.val + 176) := by decide

theorem slotChunk12 : ∀ i : Fin 16, i.val + 192 < 347 → slotFits (i.val + 192) := by decide

theorem slotChunk13 : ∀ i : Fin 16, i.val + 208 < 347 → slotFits (i.val + 208) := by decide

theorem slotChunk14 : ∀ i : Fin 16, i.val + 224 < 347 → slotFits (i.val + 224) := by decide

end ThreeFansUnit.Bipartite374

