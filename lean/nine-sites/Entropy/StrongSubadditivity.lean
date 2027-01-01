import Entropy.FiniteGibbs
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

/-! # Finite strong subadditivity from Gibbs' inequality

All marginal probabilities are finite sums of a nonnegative joint mass array.
No probabilistic inequality is taken as an assumption.
-/
namespace NonlinearStar
open Finset
namespace FiniteTriple
variable {C A B : Type*} [Fintype C] [Fintype A] [Fintype B]
variable (p : C → A → B → ℝ)

def left (c : C) (a : A) : ℝ := ∑ b, p c a b
def right (c : C) (b : B) : ℝ := ∑ a, p c a b
def total (c : C) : ℝ := ∑ a, ∑ b, p c a b
noncomputable def comparison (c : C) (a : A) (b : B) : ℝ :=
  left p c a * right p c b / total p c

theorem left_nonneg (hp : ∀ c a b, 0 ≤ p c a b) (c : C) (a : A) : 0 ≤ left p c a :=
  sum_nonneg (fun b _ => hp c a b)
theorem right_nonneg (hp : ∀ c a b, 0 ≤ p c a b) (c : C) (b : B) : 0 ≤ right p c b :=
  sum_nonneg (fun a _ => hp c a b)
theorem total_nonneg (hp : ∀ c a b, 0 ≤ p c a b) (c : C) : 0 ≤ total p c :=
  sum_nonneg (fun a _ => sum_nonneg (fun b _ => hp c a b))

theorem le_left (hp : ∀ c a b, 0 ≤ p c a b) (c : C) (a : A) (b : B) :
    p c a b ≤ left p c a :=
  single_le_sum (fun j _ => hp c a j) (mem_univ b)

theorem le_right (hp : ∀ c a b, 0 ≤ p c a b) (c : C) (a : A) (b : B) :
    p c a b ≤ right p c b :=
  single_le_sum (fun i _ => hp c i b) (mem_univ a)

theorem left_le_total (hp : ∀ c a b, 0 ≤ p c a b) (c : C) (a : A) :
    left p c a ≤ total p c :=
  single_le_sum (fun i _ => left_nonneg p hp c i) (mem_univ a)

/-- The conditional-product comparison has exactly the same total mass. -/
theorem comparison_total (c : C) :
    (∑ a, ∑ b, comparison p c a b) = total p c := by
  have hr : (∑ b, right p c b) = total p c := by
    unfold right total
    rw [sum_comm]
  simp only [comparison, ← sum_div, ← mul_sum]
  rw [hr, ← sum_mul]
  change total p c * total p c / total p c = total p c
  by_cases hz : total p c = 0
  · simp [hz]
  · field_simp

/-- Nonnegative finite conditional mutual information, including zero mass cells. -/
theorem conditional_information_nonneg (hp : ∀ c a b, 0 ≤ p c a b) :
    0 ≤ ∑ c, ∑ a, ∑ b, p c a b *
      (Real.log (p c a b) + Real.log (total p c) - Real.log (left p c a) -
        Real.log (right p c b)) := by
  have hq : ∀ c a b, 0 ≤ comparison p c a b := fun c a b =>
    div_nonneg (mul_nonneg (left_nonneg p hp c a) (right_nonneg p hp c b))
      (total_nonneg p hp c)
  have hs : ∀ c a b, 0 < p c a b → 0 < comparison p c a b := by
    intro c a b h
    exact div_pos (mul_pos (lt_of_lt_of_le h (le_left p hp c a b))
      (lt_of_lt_of_le h (le_right p hp c a b)))
      (lt_of_lt_of_le h (le_trans (le_left p hp c a b) (left_le_total p hp c a)))
  have hg := finite_gibbs (fun t : C × A × B => p t.1 t.2.1 t.2.2)
    (fun t : C × A × B => comparison p t.1 t.2.1 t.2.2)
    (fun t => hp _ _ _) (fun t => hq _ _ _) (fun t => hs _ _ _) (by
      simp only [Fintype.sum_prod_type, comparison_total, total]
      exact le_refl _)
  simp only [Fintype.sum_prod_type] at hg
  have heq (c : C) (a : A) (b : B) :
      p c a b * (Real.log (p c a b) - Real.log (comparison p c a b)) =
      p c a b * (Real.log (p c a b) + Real.log (total p c) -
        Real.log (left p c a) - Real.log (right p c b)) := by
    rcases (hp c a b).eq_or_lt with hz | h
    · simp [← hz]
    · have hl := lt_of_lt_of_le h (le_left p hp c a b)
      have hr := lt_of_lt_of_le h (le_right p hp c a b)
      have ht := lt_of_lt_of_le hl (left_le_total p hp c a)
      rw [comparison, Real.log_div (mul_pos hl hr).ne' ht.ne', Real.log_mul hl.ne' hr.ne']
      ring
  simpa only [heq] using hg

end FiniteTriple
end NonlinearStar
