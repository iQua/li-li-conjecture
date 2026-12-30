import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-! An adjugate calculation on infinite streams. The parameter k is m-1.
The three queue lengths in update order are 1, k+2, k. -/
namespace CirculantLines

variable {R : Type*} [CommRing R]

private theorem period_of_recurrence {m : ℕ} (f : ℕ → R)
    (rec : ∀ i, f (i+2*m+1) + f (i+m+1) + f (i+1) =
        f (i+2*m) + f (i+m) + f i) :
    ∀ i, f (i+3*m) = f i := by
  let sum (i : ℕ) := f (i+2*m) + f (i+m) + f i
  have step (j : ℕ) : sum (j+1) = sum j := by
    unfold sum
    rw [show j+1+2*m=j+2*m+1 by omega,show j+1+m=j+m+1 by omega]
    exact rec j
  have same (j n : ℕ) : sum (j+n) = sum j := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, step, ih]
  intro i
  have h := same i m
  unfold sum at h
  rw [show i+m+2*m=i+3*m by omega, show i+m+m=i+2*m by omega] at h
  linear_combination h

set_option maxHeartbeats 2000000 in
/-- Repeating the local rule on the three queues returns every head symbol
after 3m updates. This works even when the polynomial has repeated roots. -/
theorem streams (k : ℕ) (t u : R) (ht : t*u=1) (hs : t+u=1)
    (a b c : ℕ → R)
    (A : ∀ i, a (i+1) = a i + b i + c i)
    (B : ∀ i, b (i+(k+2)) = a i + b i + t*c i)
    (C : ∀ i, c (i+k) = -a i - u*b i) :
    (∀ i, a (i+3*(k+1)) = a i) ∧ (∀ i, b (i+3*(k+1)) = b i) ∧
    (∀ i, c (i+3*(k+1)) = c i) := by
  refine ⟨period_of_recurrence a ?_, period_of_recurrence b ?_, period_of_recurrence c ?_⟩
  · intro i
    linear_combination (norm := ring_nf)
      A (i+2*k+2) - A (i+k) + (t*u)*A i +
      B (i+k) - u*B i + C (i+k+2) + (t-1)*C i -
      (a (i+1) - a i)*ht - a i*hs
  · intro i
    linear_combination (norm := ring_nf)
      A (i+k) - t*A i + B (i+k+1) - B (i+k) + B i +
      t*C (i+1) + (1-t)*C i - (b (i+1) - b i)*ht - b i*hs
  · intro i
    linear_combination (norm := ring_nf)
      -A (i+k+2) + (1-u)*A i - u*B (i+1) + (u-1)*B i +
      C (i+k+3) - C (i+1) - C (i+k+2) - (c (i+1) - c i)*ht - c i*hs

/-- Specialization to the exact three-coordinate rule in the 15-site paper. -/
theorem ternary (k : ℕ) (a b c : ℕ → ZMod 3)
    (A : ∀ i, a (i+1) = c i + a i - b i)
    (B : ∀ i, b (i+(k+2)) = c i - a i + b i)
    (C : ∀ i, c (i+k) = -a i - b i) :
    (∀ i, a (i+3*(k+1)) = a i) ∧ (∀ i, b (i+3*(k+1)) = b i) ∧
    (∀ i, c (i+3*(k+1)) = c i) := by
  have h := streams k (-1) (-1) (R := ZMod 3) (by decide) (by decide)
    a (fun j => -b j) c
    (by intro j; rw [A]; ring)
    (by intro j; rw [B]; ring)
    (by intro j; rw [C]; ring)
  exact ⟨h.1, fun i => neg_injective (h.2.1 i), h.2.2⟩

end CirculantLines
