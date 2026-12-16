import UnitRouting

/-!
A path is (input index, vertices after its source, integer mass).
-/

namespace ThreeFansUnit

def whole : Amounts Nat where
  z := 0
  add := Nat.add
  le := Nat.le
  left := Nat.zero_add
  right := Nat.add_zero
  exchange := by
    intro a b c d
    change (a+b)+(c+d) = (a+c)+(b+d)
    omega
  refl := Nat.le_refl
  trans := Nat.le_trans
  mono := Nat.add_le_add
  bottom := Nat.zero_le

theorem whole_copies (n w : Nat) : whole.copies n w = n*w := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Amounts.succ, ih, Nat.succ_mul, Nat.add_comm]
    rfl

structure MatchingChecks (G : Network) : Prop where
  paths : G.matching.all (Shipment.valid G) = true
  delivery : (G.ids.all fun i =>
    decide (whole.served G.matching i = G.paidSlots)) = true
  load : (G.links.all fun e =>
    decide (whole.used G G.matching (edgeKey e) ≤ e.cap * (G.cost))) = true

theorem matching_feasible (G : Network) (hM : MatchingChecks G) :
    whole.feasible G G.matching (G.paidSlots) (G.cost) := by
  refine ⟨List.all_eq_true.mp hM.paths, ?_, ?_⟩
  · intro i hi
    have a := List.all_eq_true.mp hM.delivery i hi
    rw [of_decide_eq_true a]
    exact whole.refl _
  · intro e he
    have a := List.all_eq_true.mp hM.load e he
    rw [whole_copies]
    have ha : whole.used G G.matching (edgeKey e) ≤ e.cap * G.cost := of_decide_eq_true a
    exact ha

end ThreeFansUnit
