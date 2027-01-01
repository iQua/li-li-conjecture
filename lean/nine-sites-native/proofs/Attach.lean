import SupplementPoint
import NineSites.Complete

set_option autoImplicit false

/-!
# Attaching the two-table check to a longer list

This is a statement about the lists themselves. The row at position `r` must be
the displayed point, and the last two tables must be the literal matrices.
Nothing below assumes that a file parser assigns these values to those rows.
-/
namespace NineSites.Supplement
open NineSites.Topo NineSites.Checker

/-- A successful check is preserved by a change of table numbers that preserves
the referenced matrices. -/
theorem reindex {t s : Nat → Table} {n m : Nat} {f : Array Int → Option Copy}
    {x : Array Int} (h : pointOk t n f x = true) (j : Nat → Nat)
    (hj : ∀ i < n, j i < m ∧ s (j i) = t i) :
    ∃ g, pointOk s m g x = true := by
  let move (w : Copy) := { w with k := j w.k }
  refine ⟨fun v => (f v).map move, ?_⟩
  simp only [pointOk, List.all_eq_true] at h ⊢
  intro a ha
  specialize h a ha
  unfold switchOk at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  right
  cases e : f ((Array.range 36).map fun p => twice x a (p + 1)) with
  | none => simp [e] at h
  | some w =>
    simp only [e, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := hj w.k h.1
    simp only [e, Option.map_some]
    change (decide (j w.k < m) && copyOk x a (s (j w.k)) (move w)) = true
    rw [Bool.and_eq_true, decide_eq_true_iff, h2]
    exact ⟨h1, h.2⟩

/-- The two supplementary tables can be checked at their own indices. -/
theorem extension {s : Nat → Table} {m : Nat}
    (h0 : s m = d0) (h1 : s (m + 1) = d1) :
    ∀ i < 2, m + i < m + 2 ∧ s (m + i) = tab i := by
  intro i hi
  constructor
  · omega
  · interval_cases i
    · exact h0
    · exact h1

end NineSites.Supplement
