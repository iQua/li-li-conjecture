import Generalizations.BGS.SubdivisionArithmetic

/-! Retention of a positive logarithmic exponent under controlled polynomial size growth. -/

namespace LiLi.Generalizations.BGS.SubdivisionArithmetic

noncomputable def logSizeFactor (K p : ℝ) : ℝ := p + Real.log K / Real.log 2

theorem logSizeFactor_pos {K p : ℝ} (hK : 1 ≤ K) (hp : 1 ≤ p) :
    0 < logSizeFactor K p := by
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have ht : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hdiv := div_nonneg hlog ht.le
  dsimp [logSizeFactor]
  linarith

theorem log_bound_of_polynomial_size {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {K p : ℝ} (hK : 1 ≤ K) (hp : 1 ≤ p)
    (hsize : (N:ℝ) ≤ K*(n:ℝ)^p) :
    Real.log N ≤ logSizeFactor K p * Real.log n := by
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ht : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hln := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn2
  have hdiv : 0 ≤ Real.log K / Real.log 2 := div_nonneg (Real.log_nonneg hK) ht.le
  have hscale := mul_le_mul_of_nonneg_left hln hdiv
  rw [div_mul_cancel₀ _ (ne_of_gt ht)] at hscale
  have hlog := Real.log_le_log hNp hsize
  rw [Real.log_mul (ne_of_gt hKp) (ne_of_gt (Real.rpow_pos_of_pos hnp p)),Real.log_rpow hnp] at hlog
  dsimp [logSizeFactor]
  nlinarith

/-- The prefactor changes, while the logarithmic exponent is retained exactly. -/
theorem polylog_bound_of_polynomial_size {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {K p c r : ℝ} (hK : 1 ≤ K) (hp : 1 ≤ p) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hsize : (N:ℝ) ≤ K*(n:ℝ)^p) (hroute : r*(Real.log n)^c ≤ 1) :
    r*(Real.log N)^c ≤ (logSizeFactor K p)^c := by
  have hnlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hNlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hD := (logSizeFactor_pos hK hp).le
  have hlog := log_bound_of_polynomial_size hn hN hK hp hsize
  have hpow := Real.rpow_le_rpow hNlog hlog hc
  rw [Real.mul_rpow hD hnlog] at hpow
  calc
    r*(Real.log N)^c ≤ r*((logSizeFactor K p)^c*(Real.log n)^c) :=
      mul_le_mul_of_nonneg_left hpow hr
    _ = (logSizeFactor K p)^c*(r*(Real.log n)^c) := by ring
    _ ≤ (logSizeFactor K p)^c*1 :=
      mul_le_mul_of_nonneg_left hroute (Real.rpow_nonneg hD c)
    _ = _ := mul_one _

theorem sizeConstant_ge_one {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    1 ≤ sizeConstant β := by
  have hh : 1 ≤ (2:ℝ)^paddingExponent β :=
    Real.one_le_rpow (by norm_num) (paddingExponent_nonneg hβ hβ1)
  dsimp [sizeConstant]
  nlinarith

theorem subdivision_polylog_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2*m ≤ 3*n)
    {β c r : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hroute : r*(Real.log n)^c ≤ 1) :
    r*(Real.log (subdivisionSize n m (subdivisionLength n β)))^c ≤
      (logSizeFactor (sizeConstant β) (sizePower β))^c := by
  apply polylog_bound_of_polynomial_size hn
    (by dsimp [subdivisionSize]; omega)
    (sizeConstant_ge_one hβ hβ1) (sizePower_ge_one hβ hβ1) hc hr
    (subdivisionSize_polynomial_bound (by omega) hm hβ hβ1) hroute

#print axioms polylog_bound_of_polynomial_size
#print axioms subdivision_polylog_bound

end LiLi.Generalizations.BGS.SubdivisionArithmetic
