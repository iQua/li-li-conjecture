import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Data.NNRat.Lemmas

/-! A finite family of linear route costs permits exact passage from all
nonnegative rational prices to all nonnegative real prices. -/
namespace FractionalRouting
open Finset
variable {E R : Type} [Fintype E] [Fintype R]

theorem nnrat_cast_sum {J : Type*} (s : Finset J) (f : J → ℚ≥0) :
    ((∑ j ∈ s, f j : ℚ≥0) : ℝ) = ∑ j ∈ s, (f j : ℝ) := by
  exact map_sum (NNRat.castHom ℝ) f s

theorem real_prices_of_rational (load : R → E → ℕ) (cap : E → ℚ≥0)
    (h : ∀ w : E → ℚ≥0, ∃ r, ∑ a, w a * (load r a : ℚ≥0) ≤ ∑ a, w a * cap a) :
    ∀ w : E → ℝ, (∀ a, 0 ≤ w a) →
      ∃ r, ∑ a, w a * (load r a : ℝ) ≤ ∑ a, w a * (cap a : ℝ) := by
  classical
  let P : (E → ℝ) → Prop := fun w =>
    ∃ r, ∑ a, max 0 (w a) * (load r a : ℝ) ≤ ∑ a, max 0 (w a) * (cap a : ℝ)
  have hc : IsClosed {w | P w} := by
    simp only [P, Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro r
    apply isClosed_le <;> fun_prop
  have hr : ∀ q : E → ℚ, P (fun a => (q a : ℝ)) := by
    intro q
    let q' : E → ℚ≥0 := fun a => ⟨max 0 (q a), le_max_left _ _⟩
    obtain ⟨r,hr⟩ := h q'
    refine ⟨r,?_⟩
    have hcast : ∀ a, (q' a : ℝ)=max 0 (q a : ℝ) := by
      intro a
      change ((max 0 (q a) : ℚ) : ℝ)=_
      exact_mod_cast (rfl : max 0 (q a)=max 0 (q a))
    have hr' : ∑ a, (q' a : ℝ) * (load r a : ℝ) ≤ ∑ a, (q' a : ℝ) * (cap a : ℝ) := by
      have hh := (NNRat.cast_le (K := ℝ)).mpr hr
      simpa only [nnrat_cast_sum,NNRat.cast_mul,NNRat.cast_natCast] using hh
    simpa only [hcast] using hr'
  have hd : DenseRange (fun q : E → ℚ => fun a => (q a : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  intro w hw
  have hp : P w := hd.induction_on w hc hr
  simpa only [P, max_eq_right (hw _)] using hp

end FractionalRouting

