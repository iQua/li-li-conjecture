import UnitWidthSlots0
import UnitWidthSlots1
import UnitWidthSlots2
import UnitWidthSlots3
import UnitWidthSlots4
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem lift_chunk (offset j : Nat) (low : offset ≤ j) (high : j < offset+16) (hj : j<347)
    (hc : ∀ i : Fin 16, i.val+offset<347 → slotFits (i.val+offset)) : slotFits j := by
  let i : Fin 16 := ⟨j-offset, by omega⟩
  have e : i.val+offset = j := by dsimp [i]; omega
  have h := hc i (by rw [e]; exact hj)
  rwa [e] at h

theorem allSlotsFit (j : Nat) (hj : j < 347) : slotFits j := by
  by_cases h0 : j < 16
  · exact lift_chunk 0 j (by omega) (by omega) hj slotChunk0
  by_cases h1 : j < 32
  · exact lift_chunk 16 j (by omega) (by omega) hj slotChunk1
  by_cases h2 : j < 48
  · exact lift_chunk 32 j (by omega) (by omega) hj slotChunk2
  by_cases h3 : j < 64
  · exact lift_chunk 48 j (by omega) (by omega) hj slotChunk3
  by_cases h4 : j < 80
  · exact lift_chunk 64 j (by omega) (by omega) hj slotChunk4
  by_cases h5 : j < 96
  · exact lift_chunk 80 j (by omega) (by omega) hj slotChunk5
  by_cases h6 : j < 112
  · exact lift_chunk 96 j (by omega) (by omega) hj slotChunk6
  by_cases h7 : j < 128
  · exact lift_chunk 112 j (by omega) (by omega) hj slotChunk7
  by_cases h8 : j < 144
  · exact lift_chunk 128 j (by omega) (by omega) hj slotChunk8
  by_cases h9 : j < 160
  · exact lift_chunk 144 j (by omega) (by omega) hj slotChunk9
  by_cases h10 : j < 176
  · exact lift_chunk 160 j (by omega) (by omega) hj slotChunk10
  by_cases h11 : j < 192
  · exact lift_chunk 176 j (by omega) (by omega) hj slotChunk11
  by_cases h12 : j < 208
  · exact lift_chunk 192 j (by omega) (by omega) hj slotChunk12
  by_cases h13 : j < 224
  · exact lift_chunk 208 j (by omega) (by omega) hj slotChunk13
  by_cases h14 : j < 240
  · exact lift_chunk 224 j (by omega) (by omega) hj slotChunk14
  by_cases h15 : j < 256
  · exact lift_chunk 240 j (by omega) (by omega) hj slotChunk15
  by_cases h16 : j < 272
  · exact lift_chunk 256 j (by omega) (by omega) hj slotChunk16
  by_cases h17 : j < 288
  · exact lift_chunk 272 j (by omega) (by omega) hj slotChunk17
  by_cases h18 : j < 304
  · exact lift_chunk 288 j (by omega) (by omega) hj slotChunk18
  by_cases h19 : j < 320
  · exact lift_chunk 304 j (by omega) (by omega) hj slotChunk19
  by_cases h20 : j < 336
  · exact lift_chunk 320 j (by omega) (by omega) hj slotChunk20
  exact lift_chunk 336 j (by omega) (by omega) hj slotChunk21

#print axioms allSlotsFit

end ThreeFansUnit.Bipartite374

