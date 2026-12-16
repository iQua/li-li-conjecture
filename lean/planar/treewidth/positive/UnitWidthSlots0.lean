import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem slotChunk0 : ∀ i : Fin 16, i.val + 0 < 347 → slotFits (i.val + 0) := by decide

theorem slotChunk1 : ∀ i : Fin 16, i.val + 16 < 347 → slotFits (i.val + 16) := by decide

theorem slotChunk2 : ∀ i : Fin 16, i.val + 32 < 347 → slotFits (i.val + 32) := by decide

theorem slotChunk3 : ∀ i : Fin 16, i.val + 48 < 347 → slotFits (i.val + 48) := by decide

theorem slotChunk4 : ∀ i : Fin 16, i.val + 64 < 347 → slotFits (i.val + 64) := by decide

end ThreeFansUnit.Bipartite374

