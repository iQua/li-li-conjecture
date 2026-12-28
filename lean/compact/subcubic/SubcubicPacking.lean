import SubcubicUpper

/-!
A matching routing. Every path weight in the data is an integer multiple
of 1/56. To bound all loads in one pass per bit, group traversals by the
bits of an edge index. A collision could only increase the group total.
-/

namespace Subcubic
open SixRouting

def natural : Amounts Nat where
  z := 0
  add := Nat.add
  le := Nat.le
  left := Nat.zero_add
  right := Nat.add_zero
  exchange := by
    intro a b c d
    change a+b+(c+d) = a+c+(b+d)
    omega
  refl := Nat.le_refl
  trans := Nat.le_trans
  mono := Nat.add_le_add
  bottom := Nat.zero_le

theorem nat_copies (n w : Nat) : natural.copies n w = n*w := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [natural.succ, ih, Nat.succ_mul, Nat.add_comm]
    rfl

/-- A 12-bit index suffices for the paths here. Group by the smaller endpoint
then the larger one modulo 15. The proof below needs no injectivity assumption. -/
def bucket (e : Link) : Nat := e.1 * 15 + e.2 % 15

def fits : Nat → List (Entry Nat) → Bool
  | 0, xs => (xs.map Prod.snd).sum ≤ 56
  | n+1, xs => xs.isEmpty ||
     (fits n (xs.filter fun x => (bucket x.1).testBit n) &&
      fits n (xs.filter fun x => !(bucket x.1).testBit n))

theorem keep (f : Link → Bool) (e : Link) (h : f e = true) (xs : List (Entry Nat)) :
    bill natural (xs.filter (fun x => f x.1)) e = bill natural xs e := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold bill at *
    by_cases hx : f x.1 = true
    · rw [List.filter_cons_of_pos (a := x) (p := fun y => f y.1) hx, natural.cons, ih, natural.cons]
    · have hne : e ≠ x.1 := by intro he; rw [he] at h; contradiction
      rw [List.filter_cons_of_neg (a := x) (p := fun y => f y.1) hx, ih, natural.cons, if_neg hne, natural.left]

theorem bill_le_sum (e : Link) (xs : List (Entry Nat)) :
    bill natural xs e ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold bill at *
    rw [List.map_cons, List.sum_cons, natural.cons]
    apply Nat.add_le_add _ ih
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem fits_bound (n : Nat) (xs : List (Entry Nat)) (ok : fits n xs = true) (e : Link) :
    bill natural xs e ≤ 56 := by
  induction n generalizing xs with
  | zero =>
    simp only [fits, decide_eq_true_eq] at ok
    exact Nat.le_trans (bill_le_sum _ _) ok
  | succ n ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      simp only [fits, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at ok
      cases h : (bucket e).testBit n with
      | true =>
        rw [← keep (fun u => (bucket u).testBit n) e h]
        exact ih _ ok.1
      | false =>
        rw [← keep (fun u => !(bucket u).testBit n) e (by simp [h])]
        exact ih _ ok.2

namespace Net

def packingOK (g : Net) (ps : List (Packet Nat)) : Bool :=
  (ps.all fun p => g.legal p.2) &&
  (g.demand.all fun e => bill natural (orders ps) e == 54) &&
  fits 12 (uses ps)

/-- A feasible routing attaining 54/56 on every demand. -/
def Packing (g : Net) (ps : List (Packet Nat)) : Prop :=
  (∀ p ∈ ps, g.legal p.2 = true) ∧
  (∀ d ∈ g.demand, bill natural (orders ps) d = 54) ∧
  (∀ e ∈ g.physical, bill natural (uses ps) e ≤ 56)

theorem packing {g : Net} {ps : List (Packet Nat)} (ok : g.packingOK ps = true) :
    g.Packing ps := by
  simp only [packingOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1, ok.1.2, fun e _ => fits_bound _ _ ok.2 e⟩

end Net
end Subcubic
