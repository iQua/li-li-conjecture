import FiniteRoutingSeparation
import IntegerPriceExtension

namespace FractionalRouting
open Finset
variable {E R : Type} [Fintype E] [Fintype R] [DecidableEq E]

/-- Nonnegative integer toll witnesses suffice for a genuine real fractional
mixture of a finite family of integer route-load vectors. -/
theorem exists_fractional_mixture_of_nat (load : R → E → ℕ) (cap : E → ℕ)
    (h : ∀ w : E → ℕ, ∃ r, ∑ a, w a * load r a ≤ ∑ a, w a * cap a) :
    ∃ (B : Type) (_ : Fintype B) (weight : B → ℝ) (route : B → R),
      (∀ b, 0 ≤ weight b) ∧ ∑ b, weight b = 1 ∧
      ∀ a, ∑ b, weight b * (load (route b) a : ℝ) ≤ (cap a : ℝ) := by
  apply exists_fractional_mixture (fun r a => (load r a : ℝ)) (fun a => (cap a : ℝ))
  simpa only [NNRat.cast_natCast] using
    real_prices_of_rational load (fun a => (cap a : ℚ≥0)) (rational_prices_of_nat load cap h)

end FractionalRouting

#print axioms FractionalRouting.exists_fractional_mixture_of_nat
