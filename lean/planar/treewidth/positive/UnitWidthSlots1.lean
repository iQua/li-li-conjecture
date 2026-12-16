import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem slotChunk5 : ∀ i : Fin 16, i.val + 80 < 347 → slotFits (i.val + 80) := by decide

theorem slotChunk6 : ∀ i : Fin 16, i.val + 96 < 347 → slotFits (i.val + 96) := by decide

theorem slotChunk7 : ∀ i : Fin 16, i.val + 112 < 347 → slotFits (i.val + 112) := by decide

theorem slotChunk8 : ∀ i : Fin 16, i.val + 128 < 347 → slotFits (i.val + 128) := by decide

theorem slotChunk9 : ∀ i : Fin 16, i.val + 144 < 347 → slotFits (i.val + 144) := by decide

end ThreeFansUnit.Bipartite374

