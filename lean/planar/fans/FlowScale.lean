import Matching

/-! Lifting integer path weights to multiples of any common unit. -/
namespace ThreeFans

variable {W : Type}

def rescalePath (L : Amounts W) (v : W) (p : Shipment Nat) : Shipment W :=
  ⟨p.k, p.tail, L.copies p.mass v⟩

theorem rescale_served (L : Amounts W) (v : W) (ps : List (Shipment Nat)) (i : Nat) :
    L.served (ps.map (rescalePath L v)) i = L.copies (whole.served ps i) v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change L.add (if i = p.k then L.copies p.mass v else L.z)
      (L.served (ps.map (rescalePath L v)) i) =
      L.copies ((if i = p.k then p.mass else 0) + whole.served ps i) v
    rw [ih, L.copies_add]
    split <;> rfl

theorem rescale_used (G : Network) (L : Amounts W) (v : W) (ps : List (Shipment Nat)) (k : Port) :
    L.used G (ps.map (rescalePath L v)) k = L.copies (whole.used G ps k) v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change L.add (L.copies ((p.trace G).count k) (L.copies p.mass v))
      (L.used G (ps.map (rescalePath L v)) k) =
      L.copies (whole.copies ((p.trace G).count k) p.mass + whole.used G ps k) v
    rw [ih, whole_copies, L.copies_mul, L.copies_add]

theorem rescale_flow {G : Network} {ps : List (Shipment Nat)} {n t : Nat}
    (h : whole.feasible G ps n t) (L : Amounts W) (v : W) :
    L.feasible G (ps.map (rescalePath L v)) (L.copies n v) (L.copies t v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h.1 p' hp'
  · intro i hi
    rw [rescale_served]
    exact L.copies_mono (h.2.1 i hi) v
  · intro e he
    have he' := h.2.2 e he
    rw [whole_copies] at he'
    rw [rescale_used, L.copies_mul]
    exact L.copies_mono he' v

end ThreeFans
