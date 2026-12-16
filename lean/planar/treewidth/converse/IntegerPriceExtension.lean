import RealPriceExtension

namespace FractionalRouting
open Finset
variable {E R : Type} [Fintype E]

theorem rational_prices_of_nat (load : R → E → ℕ) (cap : E → ℕ)
    (h : ∀ w : E → ℕ, ∃ r, ∑ a, w a * load r a ≤ ∑ a, w a * cap a) :
    ∀ w : E → ℚ≥0, ∃ r, ∑ a, w a * (load r a : ℚ≥0) ≤ ∑ a, w a * cap a := by
  classical
  intro w
  let Q : ℕ := ∏ i : E, (w i).den
  have Qpos : 0 < Q := Finset.prod_pos (fun i _ => (w i).den_pos)
  let z : E → ℕ := fun i => (w i).num * ∏ j ∈ Finset.univ.erase i, (w j).den
  have hz (i : E) : (z i : ℚ≥0) = (Q : ℚ≥0) * w i := by
    have hp : Q = (w i).den * ∏ j ∈ Finset.univ.erase i, (w j).den :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hwd : w i * ((w i).den : ℚ≥0) = ((w i).num : ℚ≥0) := by
      calc
        w i * ((w i).den : ℚ≥0) =
          (((w i).num : ℚ≥0) / ((w i).den : ℚ≥0)) * ((w i).den : ℚ≥0) :=
            congrArg (fun x : ℚ≥0 => x * ((w i).den : ℚ≥0)) (NNRat.num_div_den (w i)).symm
        _ = _ := div_mul_cancel₀ _ (by exact_mod_cast (w i).den_ne_zero)
    rw [hp]
    simp only [z, Nat.cast_mul]
    rw [← hwd]
    ac_rfl
  obtain ⟨r, hr⟩ := h z
  have hh :
      (∑ a, (z a : ℚ≥0) * (load r a : ℚ≥0)) ≤ ∑ a, (z a : ℚ≥0) * (cap a : ℚ≥0) := by
    exact_mod_cast hr
  simp only [hz, mul_assoc, ← Finset.mul_sum] at hh
  exact ⟨r, le_of_mul_le_mul_left hh (by exact_mod_cast Qpos)⟩

end FractionalRouting

#print axioms FractionalRouting.rational_prices_of_nat
