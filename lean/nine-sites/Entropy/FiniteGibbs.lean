import Entropy.FiniteProbability

set_option autoImplicit false

/-! # Finite Gibbs inequality from the real logarithm inequality

This file proves, rather than postulates, finite relative-entropy nonnegativity.
Zero-probability outcomes are included explicitly.
-/
namespace NonlinearStar
open Finset

lemma gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  rcases hp.eq_or_lt with hz | hp
  · rw [← hz]
    simp only [zero_sub, zero_mul]
    linarith
  · have hq := hs hp
    have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have heq : p * (q / p - 1) = q - p := by field_simp
    rw [heq] at hm
    nlinarith

/-- Finite Gibbs inequality, allowing q's total mass to be smaller than p's. -/
theorem finite_gibbs {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i)
    (hmass : (∑ i, q i) ≤ ∑ i, p i) :
    0 ≤ ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) =>
    gibbs_term (hp i) (hq i) (hs i))
  rw [sum_sub_distrib] at hsum
  linarith

namespace FiniteLaw
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
  (p : FiniteLaw Ω)

noncomputable def pushMass (f : Ω → Γ) (a : Γ) : ℝ :=
  ∑ ω, if f ω = a then p.mass ω else 0

theorem pushMass_nonneg (f : Ω → Γ) (a : Γ) : 0 ≤ p.pushMass f a := by
  apply sum_nonneg
  intro ω _
  split_ifs <;> simp [p.nonneg]

/-- Exact finite pushforward integration formula. -/
theorem pushforward_sum (f : Ω → Γ) (F : Γ → ℝ) :
    (∑ a, p.pushMass f a * F a) = ∑ ω, p.mass ω * F (f ω) := by
  classical
  simp only [pushMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [sum_eq_single (f ω)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem pushMass_total (f : Ω → Γ) : (∑ a, p.pushMass f a) = 1 := by
  have hh := p.pushforward_sum f (fun _ => 1)
  simpa [p.total] using hh

/-- Pushforward finite probability law, built from actual finite sums. -/
noncomputable def map (f : Ω → Γ) : FiniteLaw Γ where
  mass := p.pushMass f
  nonneg := p.pushMass_nonneg f
  total := p.pushMass_total f

noncomputable def rvEntropy (f : Ω → Γ) : ℝ :=
  - ∑ a, p.pushMass f a * Real.log (p.pushMass f a)

theorem rvEntropy_eq_expectation (f : Ω → Γ) :
    p.rvEntropy f = - ∑ ω, p.mass ω * Real.log (p.pushMass f (f ω)) := by
  exact congrArg Neg.neg (p.pushforward_sum f (fun a => Real.log (p.pushMass f a)))

end FiniteLaw
end NonlinearStar
