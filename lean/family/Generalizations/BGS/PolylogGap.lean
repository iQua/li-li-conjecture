import Generalizations.BGS.GrowthBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Positive polylogarithmic routing separation on the actual constructed family. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

open LiLi.PathCompleteness

noncomputable def gapExponent (S : ScalarInstance) : ℝ :=
  Real.log (1/S.ceiling) / Real.log S.growthA

theorem gapExponent_pos (S : ScalarInstance) (hgap : S.ceiling < 1) : 0 < S.gapExponent := by
  have hρ := S.ceiling_pos
  have hr : 1 < 1/S.ceiling := (lt_div_iff₀ hρ).mpr (by simpa using hgap)
  have hA : (1:ℝ) < S.growthA := by exact_mod_cast S.growthA_gt_one
  exact div_pos (Real.log_pos hr) (Real.log_pos hA)

theorem log_vertexCount_nonneg (S : ScalarInstance) : 0 ≤ Real.log S.vertexCount := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ S.vertexCount from S.vertexCount_pos)

theorem iterate_log_vertexCount_bound (S : ScalarInstance) (n : ℕ) :
    Real.log (S.iterate n).vertexCount ≤ (S.growthA : ℝ)^(2^n) := by
  have hv : (0:ℝ) < (S.iterate n).vertexCount := by exact_mod_cast (S.iterate n).vertexCount_pos
  have hs : ((S.iterate n).vertexCount : ℝ) ≤ (2:ℝ)^(S.growthA^(2^n)) := by
    exact_mod_cast S.iterate_vertexCount_bound n
  have hh := Real.log_le_log hv hs
  rw [Real.log_pow] at hh
  have htwo : Real.log 2 ≤ (1:ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hnon : (0:ℝ) ≤ (S.growthA : ℝ)^(2^n) := pow_nonneg (Nat.cast_nonneg _) _
  rw [Nat.cast_pow] at hh
  nlinarith

theorem growthA_rpow_gapExponent (S : ScalarInstance) (hgap : S.ceiling < 1) :
    (S.growthA : ℝ)^S.gapExponent = 1/S.ceiling := by
  have hA : (1:ℝ) < S.growthA := by exact_mod_cast S.growthA_gt_one
  have hl : Real.log (S.growthA : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hA)
  rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hA),gapExponent]
  have he : Real.log (S.growthA : ℝ) *
      (Real.log (1/S.ceiling)/Real.log (S.growthA : ℝ)) = Real.log (1/S.ceiling) := by
    field_simp
  rw [he,Real.exp_log (div_pos zero_lt_one S.ceiling_pos)]

theorem iterate_log_power_bound (S : ScalarInstance) (hgap : S.ceiling < 1) (n : ℕ) :
    (Real.log (S.iterate n).vertexCount)^S.gapExponent ≤ (1/S.ceiling)^(2^n) := by
  have hA : (0:ℝ) ≤ S.growthA := Nat.cast_nonneg _
  calc
    (Real.log (S.iterate n).vertexCount)^S.gapExponent ≤
        ((S.growthA : ℝ)^(2^n))^S.gapExponent :=
      Real.rpow_le_rpow (S.iterate n).log_vertexCount_nonneg
        (S.iterate_log_vertexCount_bound n) (S.gapExponent_pos hgap).le
    _ = (S.growthA : ℝ)^(((2^n : ℕ) : ℝ)*S.gapExponent) :=
      (Real.rpow_natCast_mul hA (2^n) S.gapExponent).symm
    _ = (S.growthA : ℝ)^(S.gapExponent*((2^n : ℕ) : ℝ)) := by congr 1; ring
    _ = ((S.growthA : ℝ)^S.gapExponent)^((2^n : ℕ) : ℝ) := Real.rpow_mul hA _ _
    _ = (1/S.ceiling)^(2^n) := by rw [S.growthA_rpow_gapExponent hgap,Real.rpow_natCast]

/-- The ordinary shared-edge fractional routing value has an inverse
polylogarithmic ceiling. Each same graph also has positive finite integral
block codes attaining every common rate below one. -/
theorem polylog_routing_bound (S : ScalarInstance) (hgap : S.ceiling < 1) (n : ℕ)
    [DecidableEq (S.iterate n).W] (r : ℝ)
    (hroute : FractionalFeasible
      (tail := fun e => (S.iterate n).graph.endpoint e false)
      (head := fun e => (S.iterate n).graph.endpoint e true)
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (fun _ => 1) r) :
    r * (Real.log (S.iterate n).vertexCount)^S.gapExponent ≤ 1 := by
  have hr := (S.iterate n).routing_rate_le r hroute
  rw [iterate_ceiling] at hr
  have hp := S.iterate_log_power_bound hgap n
  have hnon := Real.rpow_nonneg (S.iterate n).log_vertexCount_nonneg S.gapExponent
  calc
    r * (Real.log (S.iterate n).vertexCount)^S.gapExponent ≤
        S.ceiling^(2^n) * (Real.log (S.iterate n).vertexCount)^S.gapExponent :=
      mul_le_mul_of_nonneg_right hr hnon
    _ ≤ S.ceiling^(2^n) * (1/S.ceiling)^(2^n) :=
      mul_le_mul_of_nonneg_left hp (pow_nonneg S.ceiling_pos.le _)
    _ = 1 := by rw [← mul_pow,one_div,mul_inv_cancel₀ (ne_of_gt S.ceiling_pos),one_pow]

#print axioms gapExponent_pos
#print axioms iterate_log_vertexCount_bound
#print axioms polylog_routing_bound

end LiLi.Generalizations.BGS.ScalarInstance
