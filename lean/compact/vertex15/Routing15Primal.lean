import Routing15
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace Routing15
/-- Fifty-one shortest paths, at capacity 56 with 54 units per demand. -/
def witness : List Packet := [
  ⟨2, 3, 5, (Walk.step (a := 1) (v := 0) (b := 12) (c := 4) 0 (by decide) (Walk.step (a := 0) (v := 6) (b := 12) (c := 2) 25 (by decide) (Walk.step (a := 6) (v := 12) (b := 12) (c := 0) 31 (by decide) (Walk.nil 12))))⟩,
  ⟨3, 5, 5, (Walk.step (a := 2) (v := 1) (b := 13) (c := 4) 1 (by decide) (Walk.step (a := 1) (v := 7) (b := 13) (c := 2) 26 (by decide) (Walk.step (a := 7) (v := 13) (b := 13) (c := 0) 32 (by decide) (Walk.nil 13))))⟩,
  ⟨4, 7, 5, (Walk.step (a := 3) (v := 2) (b := 14) (c := 4) 2 (by decide) (Walk.step (a := 2) (v := 8) (b := 14) (c := 2) 27 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14))))⟩,
  ⟨1, 11, 5, (Walk.step (a := 0) (v := 6) (b := 11) (c := 3) 25 (by decide) (Walk.step (a := 6) (v := 5) (b := 11) (c := 2) 5 (by decide) (Walk.step (a := 5) (v := 11) (b := 11) (c := 0) 30 (by decide) (Walk.nil 11))))⟩,
  ⟨2, 11, 5, (Walk.step (a := 1) (v := 7) (b := 12) (c := 3) 26 (by decide) (Walk.step (a := 7) (v := 6) (b := 12) (c := 2) 6 (by decide) (Walk.step (a := 6) (v := 12) (b := 12) (c := 0) 31 (by decide) (Walk.nil 12))))⟩,
  ⟨3, 11, 5, (Walk.step (a := 2) (v := 8) (b := 13) (c := 3) 27 (by decide) (Walk.step (a := 8) (v := 7) (b := 13) (c := 2) 7 (by decide) (Walk.step (a := 7) (v := 13) (b := 13) (c := 0) 32 (by decide) (Walk.nil 13))))⟩,
  ⟨4, 11, 5, (Walk.step (a := 3) (v := 9) (b := 14) (c := 3) 28 (by decide) (Walk.step (a := 9) (v := 8) (b := 14) (c := 2) 8 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14))))⟩,
  ⟨1, 7, 5, (Walk.step (a := 0) (v := 6) (b := 11) (c := 3) 25 (by decide) (Walk.step (a := 6) (v := 12) (b := 11) (c := 1) 31 (by decide) (Walk.step (a := 12) (v := 11) (b := 11) (c := 0) 11 (by decide) (Walk.nil 11))))⟩,
  ⟨2, 5, 5, (Walk.step (a := 1) (v := 7) (b := 12) (c := 3) 26 (by decide) (Walk.step (a := 7) (v := 13) (b := 12) (c := 1) 32 (by decide) (Walk.step (a := 13) (v := 12) (b := 12) (c := 0) 12 (by decide) (Walk.nil 12))))⟩,
  ⟨3, 3, 5, (Walk.step (a := 2) (v := 8) (b := 13) (c := 3) 27 (by decide) (Walk.step (a := 8) (v := 14) (b := 13) (c := 1) 33 (by decide) (Walk.step (a := 14) (v := 13) (b := 13) (c := 0) 13 (by decide) (Walk.nil 13))))⟩,
  ⟨1, 14, 5, (Walk.step (a := 0) (v := 1) (b := 11) (c := 4) 0 (by decide) (Walk.step (a := 1) (v := 5) (b := 11) (c := 2) 15 (by decide) (Walk.step (a := 5) (v := 11) (b := 11) (c := 0) 30 (by decide) (Walk.nil 11))))⟩,
  ⟨2, 17, 5, (Walk.step (a := 1) (v := 2) (b := 12) (c := 4) 1 (by decide) (Walk.step (a := 2) (v := 6) (b := 12) (c := 2) 16 (by decide) (Walk.step (a := 6) (v := 12) (b := 12) (c := 0) 31 (by decide) (Walk.nil 12))))⟩,
  ⟨3, 16, 5, (Walk.step (a := 2) (v := 3) (b := 13) (c := 4) 2 (by decide) (Walk.step (a := 3) (v := 7) (b := 13) (c := 2) 17 (by decide) (Walk.step (a := 7) (v := 13) (b := 13) (c := 0) 32 (by decide) (Walk.nil 13))))⟩,
  ⟨4, 15, 5, (Walk.step (a := 3) (v := 4) (b := 14) (c := 4) 3 (by decide) (Walk.step (a := 4) (v := 8) (b := 14) (c := 2) 18 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14))))⟩,
  ⟨4, 14, 5, (Walk.step (a := 3) (v := 9) (b := 14) (c := 3) 28 (by decide) (Walk.step (a := 9) (v := 13) (b := 14) (c := 1) 23 (by decide) (Walk.step (a := 13) (v := 14) (b := 14) (c := 0) 13 (by decide) (Walk.nil 14))))⟩,
  ⟨3, 17, 5, (Walk.step (a := 2) (v := 8) (b := 13) (c := 3) 27 (by decide) (Walk.step (a := 8) (v := 12) (b := 13) (c := 1) 22 (by decide) (Walk.step (a := 12) (v := 13) (b := 13) (c := 0) 12 (by decide) (Walk.nil 13))))⟩,
  ⟨2, 16, 5, (Walk.step (a := 1) (v := 7) (b := 12) (c := 3) 26 (by decide) (Walk.step (a := 7) (v := 11) (b := 12) (c := 1) 21 (by decide) (Walk.step (a := 11) (v := 12) (b := 12) (c := 0) 11 (by decide) (Walk.nil 12))))⟩,
  ⟨1, 15, 5, (Walk.step (a := 0) (v := 6) (b := 11) (c := 3) 25 (by decide) (Walk.step (a := 6) (v := 10) (b := 11) (c := 1) 20 (by decide) (Walk.step (a := 10) (v := 11) (b := 11) (c := 0) 10 (by decide) (Walk.nil 11))))⟩,
  ⟨1, 4, 5, (Walk.step (a := 0) (v := 4) (b := 11) (c := 3) 14 (by decide) (Walk.step (a := 4) (v := 5) (b := 11) (c := 2) 4 (by decide) (Walk.step (a := 5) (v := 11) (b := 11) (c := 0) 30 (by decide) (Walk.nil 11))))⟩,
  ⟨3, 2, 5, (Walk.step (a := 2) (v := 6) (b := 13) (c := 3) 16 (by decide) (Walk.step (a := 6) (v := 7) (b := 13) (c := 2) 6 (by decide) (Walk.step (a := 7) (v := 13) (b := 13) (c := 0) 32 (by decide) (Walk.nil 13))))⟩,
  ⟨4, 3, 5, (Walk.step (a := 3) (v := 7) (b := 14) (c := 3) 17 (by decide) (Walk.step (a := 7) (v := 8) (b := 14) (c := 2) 7 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14))))⟩,
  ⟨4, 4, 5, (Walk.step (a := 3) (v := 9) (b := 14) (c := 3) 28 (by decide) (Walk.step (a := 9) (v := 10) (b := 14) (c := 2) 9 (by decide) (Walk.step (a := 10) (v := 14) (b := 14) (c := 0) 24 (by decide) (Walk.nil 14))))⟩,
  ⟨2, 2, 5, (Walk.step (a := 1) (v := 7) (b := 12) (c := 3) 26 (by decide) (Walk.step (a := 7) (v := 8) (b := 12) (c := 2) 7 (by decide) (Walk.step (a := 8) (v := 12) (b := 12) (c := 0) 22 (by decide) (Walk.nil 12))))⟩,
  ⟨1, 3, 5, (Walk.step (a := 0) (v := 6) (b := 11) (c := 3) 25 (by decide) (Walk.step (a := 6) (v := 7) (b := 11) (c := 2) 6 (by decide) (Walk.step (a := 7) (v := 11) (b := 11) (c := 0) 21 (by decide) (Walk.nil 11))))⟩,
  ⟨5, 10, 5, (Walk.step (a := 0) (v := 4) (b := 9) (c := 3) 14 (by decide) (Walk.step (a := 4) (v := 10) (b := 9) (c := 1) 29 (by decide) (Walk.step (a := 10) (v := 9) (b := 9) (c := 0) 9 (by decide) (Walk.nil 9))))⟩,
  ⟨6, 9, 5, (Walk.step (a := 1) (v := 5) (b := 10) (c := 3) 15 (by decide) (Walk.step (a := 5) (v := 11) (b := 10) (c := 1) 30 (by decide) (Walk.step (a := 11) (v := 10) (b := 10) (c := 0) 10 (by decide) (Walk.nil 10))))⟩,
  ⟨10, 10, 5, (Walk.step (a := 5) (v := 4) (b := 14) (c := 4) 4 (by decide) (Walk.step (a := 4) (v := 10) (b := 14) (c := 2) 29 (by decide) (Walk.step (a := 10) (v := 14) (b := 14) (c := 0) 24 (by decide) (Walk.nil 14))))⟩,
  ⟨9, 9, 5, (Walk.step (a := 4) (v := 3) (b := 13) (c := 4) 3 (by decide) (Walk.step (a := 3) (v := 9) (b := 13) (c := 2) 28 (by decide) (Walk.step (a := 9) (v := 13) (b := 13) (c := 0) 23 (by decide) (Walk.nil 13))))⟩,
  ⟨5, 28, 5, (Walk.step (a := 0) (v := 4) (b := 9) (c := 3) 14 (by decide) (Walk.step (a := 4) (v := 5) (b := 9) (c := 2) 4 (by decide) (Walk.step (a := 5) (v := 9) (b := 9) (c := 0) 19 (by decide) (Walk.nil 9))))⟩,
  ⟨6, 33, 5, (Walk.step (a := 1) (v := 5) (b := 10) (c := 3) 15 (by decide) (Walk.step (a := 5) (v := 6) (b := 10) (c := 2) 5 (by decide) (Walk.step (a := 6) (v := 10) (b := 10) (c := 0) 20 (by decide) (Walk.nil 10))))⟩,
  ⟨7, 37, 5, (Walk.step (a := 2) (v := 6) (b := 11) (c := 3) 16 (by decide) (Walk.step (a := 6) (v := 7) (b := 11) (c := 2) 6 (by decide) (Walk.step (a := 7) (v := 11) (b := 11) (c := 0) 21 (by decide) (Walk.nil 11))))⟩,
  ⟨10, 28, 5, (Walk.step (a := 5) (v := 9) (b := 14) (c := 3) 19 (by decide) (Walk.step (a := 9) (v := 10) (b := 14) (c := 2) 9 (by decide) (Walk.step (a := 10) (v := 14) (b := 14) (c := 0) 24 (by decide) (Walk.nil 14))))⟩,
  ⟨9, 33, 5, (Walk.step (a := 4) (v := 8) (b := 13) (c := 3) 18 (by decide) (Walk.step (a := 8) (v := 9) (b := 13) (c := 2) 8 (by decide) (Walk.step (a := 9) (v := 13) (b := 13) (c := 0) 23 (by decide) (Walk.nil 13))))⟩,
  ⟨8, 37, 5, (Walk.step (a := 3) (v := 7) (b := 12) (c := 3) 17 (by decide) (Walk.step (a := 7) (v := 8) (b := 12) (c := 2) 7 (by decide) (Walk.step (a := 8) (v := 12) (b := 12) (c := 0) 22 (by decide) (Walk.nil 12))))⟩,
  ⟨7, 2, 5, (Walk.step (a := 2) (v := 3) (b := 11) (c := 4) 2 (by decide) (Walk.step (a := 3) (v := 9) (b := 11) (c := 2) 28 (by decide) (Walk.step (a := 9) (v := 10) (b := 11) (c := 1) 9 (by decide) (Walk.step (a := 10) (v := 11) (b := 11) (c := 0) 10 (by decide) (Walk.nil 11)))))⟩,
  ⟨8, 2, 5, (Walk.step (a := 3) (v := 4) (b := 12) (c := 4) 3 (by decide) (Walk.step (a := 4) (v := 5) (b := 12) (c := 3) 4 (by decide) (Walk.step (a := 5) (v := 11) (b := 12) (c := 1) 30 (by decide) (Walk.step (a := 11) (v := 12) (b := 12) (c := 0) 11 (by decide) (Walk.nil 12)))))⟩,
  ⟨5, 12, 5, (Walk.step (a := 0) (v := 1) (b := 9) (c := 4) 0 (by decide) (Walk.step (a := 1) (v := 2) (b := 9) (c := 3) 1 (by decide) (Walk.step (a := 2) (v := 8) (b := 9) (c := 1) 27 (by decide) (Walk.step (a := 8) (v := 9) (b := 9) (c := 0) 8 (by decide) (Walk.nil 9)))))⟩,
  ⟨6, 12, 5, (Walk.step (a := 1) (v := 2) (b := 10) (c := 4) 1 (by decide) (Walk.step (a := 2) (v := 3) (b := 10) (c := 3) 2 (by decide) (Walk.step (a := 3) (v := 9) (b := 10) (c := 1) 28 (by decide) (Walk.step (a := 9) (v := 10) (b := 10) (c := 0) 9 (by decide) (Walk.nil 10)))))⟩,
  ⟨7, 15, 5, (Walk.step (a := 2) (v := 3) (b := 11) (c := 4) 2 (by decide) (Walk.step (a := 3) (v := 4) (b := 11) (c := 3) 3 (by decide) (Walk.step (a := 4) (v := 10) (b := 11) (c := 1) 29 (by decide) (Walk.step (a := 10) (v := 11) (b := 11) (c := 0) 10 (by decide) (Walk.nil 11)))))⟩,
  ⟨10, 12, 5, (Walk.step (a := 5) (v := 6) (b := 14) (c := 4) 5 (by decide) (Walk.step (a := 6) (v := 12) (b := 14) (c := 2) 31 (by decide) (Walk.step (a := 12) (v := 13) (b := 14) (c := 1) 12 (by decide) (Walk.step (a := 13) (v := 14) (b := 14) (c := 0) 13 (by decide) (Walk.nil 14)))))⟩,
  ⟨9, 12, 5, (Walk.step (a := 4) (v := 5) (b := 13) (c := 4) 4 (by decide) (Walk.step (a := 5) (v := 11) (b := 13) (c := 2) 30 (by decide) (Walk.step (a := 11) (v := 12) (b := 13) (c := 1) 11 (by decide) (Walk.step (a := 12) (v := 13) (b := 13) (c := 0) 12 (by decide) (Walk.nil 13)))))⟩,
  ⟨8, 15, 5, (Walk.step (a := 3) (v := 4) (b := 12) (c := 4) 3 (by decide) (Walk.step (a := 4) (v := 10) (b := 12) (c := 2) 29 (by decide) (Walk.step (a := 10) (v := 11) (b := 12) (c := 1) 10 (by decide) (Walk.step (a := 11) (v := 12) (b := 12) (c := 0) 11 (by decide) (Walk.nil 12)))))⟩,
  ⟨5, 4, 5, (Walk.step (a := 0) (v := 1) (b := 9) (c := 4) 0 (by decide) (Walk.step (a := 1) (v := 2) (b := 9) (c := 3) 1 (by decide) (Walk.step (a := 2) (v := 3) (b := 9) (c := 2) 2 (by decide) (Walk.step (a := 3) (v := 9) (b := 9) (c := 0) 28 (by decide) (Walk.nil 9)))))⟩,
  ⟨10, 4, 5, (Walk.step (a := 5) (v := 11) (b := 14) (c := 3) 30 (by decide) (Walk.step (a := 11) (v := 12) (b := 14) (c := 2) 11 (by decide) (Walk.step (a := 12) (v := 13) (b := 14) (c := 1) 12 (by decide) (Walk.step (a := 13) (v := 14) (b := 14) (c := 0) 13 (by decide) (Walk.nil 14)))))⟩,
  ⟨0, 8, 6, (Walk.step (a := 0) (v := 4) (b := 14) (c := 4) 14 (by decide) (Walk.step (a := 4) (v := 8) (b := 14) (c := 2) 18 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14))))⟩,
  ⟨0, 8, 6, (Walk.step (a := 0) (v := 6) (b := 14) (c := 4) 25 (by decide) (Walk.step (a := 6) (v := 10) (b := 14) (c := 2) 20 (by decide) (Walk.step (a := 10) (v := 14) (b := 14) (c := 0) 24 (by decide) (Walk.nil 14))))⟩,
  ⟨0, 6, 6, (Walk.step (a := 0) (v := 4) (b := 14) (c := 4) 14 (by decide) (Walk.step (a := 4) (v := 10) (b := 14) (c := 2) 29 (by decide) (Walk.step (a := 10) (v := 14) (b := 14) (c := 0) 24 (by decide) (Walk.nil 14))))⟩,
  ⟨0, 6, 6, (Walk.step (a := 0) (v := 6) (b := 14) (c := 4) 25 (by decide) (Walk.step (a := 6) (v := 12) (b := 14) (c := 2) 31 (by decide) (Walk.step (a := 12) (v := 13) (b := 14) (c := 1) 12 (by decide) (Walk.step (a := 13) (v := 14) (b := 14) (c := 0) 13 (by decide) (Walk.nil 14)))))⟩,
  ⟨0, 6, 6, (Walk.step (a := 0) (v := 1) (b := 14) (c := 5) 0 (by decide) (Walk.step (a := 1) (v := 2) (b := 14) (c := 4) 1 (by decide) (Walk.step (a := 2) (v := 8) (b := 14) (c := 2) 27 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14)))))⟩,
  ⟨0, 3, 6, (Walk.step (a := 0) (v := 6) (b := 14) (c := 4) 25 (by decide) (Walk.step (a := 6) (v := 7) (b := 14) (c := 3) 6 (by decide) (Walk.step (a := 7) (v := 8) (b := 14) (c := 2) 7 (by decide) (Walk.step (a := 8) (v := 14) (b := 14) (c := 0) 33 (by decide) (Walk.nil 14)))))⟩,
  ⟨0, 17, 6, (Walk.step (a := 0) (v := 1) (b := 14) (c := 5) 0 (by decide) (Walk.step (a := 1) (v := 7) (b := 14) (c := 3) 26 (by decide) (Walk.step (a := 7) (v := 13) (b := 14) (c := 1) 32 (by decide) (Walk.step (a := 13) (v := 14) (b := 14) (c := 0) 13 (by decide) (Walk.nil 14)))))⟩
]
theorem witness_delivery : ∀ k, delivered witness k = 54 := by decide
theorem witness_load : ∀ e, edgeUse witness e = 56 := by decide
theorem scaled_routing_witness : ∃ ps, (∀ k, delivered ps k = 54) ∧ (∀ e, edgeUse ps e = 56) :=
  ⟨witness, witness_delivery, witness_load⟩
end Routing15
#print axioms Routing15.scaled_routing_witness
