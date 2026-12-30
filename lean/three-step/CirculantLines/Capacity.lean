import CirculantLines.Transmission

namespace CirculantLines.Line

/-- The bit count and round count are in the same units. -/
theorem achieved {s : ℕ} (hs : 1 ≤ s) (B : ℕ) :
    (2*(B:ℝ))/(2*(B:ℝ)+(3*(s:ℝ)+4)) ∈ rates s := by
  have e : 2*B+sites s-2 = 2*B+(3*s+4) := by unfold sites; omega
  refine ⟨Bits B,inferInstance,2*B+sites s-2,by omega,⟨interleaved hs B⟩,?_⟩
  rw [e]
  simp only [Bits,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  ring

/-- The coding supremum under arbitrary fixed schedules is one. -/
theorem coding_supremum {s : ℕ} (hs : 1 ≤ s) : IsLUB (rates s) 1 := by
  refine ⟨rate_upper s,?_⟩
  intro r upper
  by_contra! h
  have he : 0 < 1-r := by linarith
  have hD : (0:ℝ) < 3*s+4 := by positivity
  obtain ⟨B,hB⟩ := exists_nat_gt ((3*(s:ℝ)+4)/(1-r))
  have big := (div_lt_iff₀ he).mp hB
  have pos : (0:ℝ) < 2*B+(3*s+4) := by positivity
  have hmax := (div_le_iff₀ pos).mp (upper (achieved hs B))
  linarith [mul_lt_mul_of_pos_right h hD]

/-- Both rates use the parameter m = s + 2 in the text. -/
theorem coding_supremum_m {m : ℕ} (hm : 3 ≤ m) : IsLUB (rates (m-2)) 1 :=
  coding_supremum (by omega)

end CirculantLines.Line
