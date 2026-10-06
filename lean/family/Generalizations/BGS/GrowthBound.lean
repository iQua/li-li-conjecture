import Generalizations.BGS.VertexSize

/-! Explicit natural-number growth bounds for the actual tensor family. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

/-- The extra factor three is absorbed with a bound valid for every positive b. -/
theorem amplify_three_m_bound (S : ScalarInstance) :
    3*S.amplify.m ≤ (3*S.m)^(4*(S.b*S.b)) := by
  have hm := S.amplify_m_bound
  have hp : 1 ≤ (S.m+1)^(2*(S.b*S.b)) := Nat.one_le_pow _ _ (by omega)
  have hbase : S.m+1 ≤ 3*S.m := by have := S.m_pos; omega
  have hpow := Nat.pow_le_pow_left hbase (2*(S.b*S.b))
  have hb : 1 ≤ S.b*S.b := Nat.mul_pos S.b_pos S.b_pos
  calc
    3*S.amplify.m ≤ 9*(S.m*S.m)*(S.m+1)^(2*(S.b*S.b)) := by nlinarith
    _ ≤ 9*(S.m*S.m)*(3*S.m)^(2*(S.b*S.b)) := Nat.mul_le_mul_left _ hpow
    _ = (3*S.m)^(2*(S.b*S.b)+2) := by rw [pow_add,pow_two]; ring
    _ ≤ (3*S.m)^(4*(S.b*S.b)) :=
      Nat.pow_le_pow_right (by have := S.m_pos; omega) (by omega)

def growthC (S : ScalarInstance) : ℕ := max (3*S.m) S.b + 1

def growthA (S : ScalarInstance) : ℕ := 4*S.growthC*S.growthC

theorem growthC_pos (S : ScalarInstance) : 0 < S.growthC := by simp [growthC]

theorem growthA_gt_one (S : ScalarInstance) : 1 < S.growthA := by
  have := S.growthC_pos
  dsimp [growthA]
  nlinarith

theorem growthA_ge_three_m (S : ScalarInstance) : 3*S.m ≤ S.growthA := by
  have hc : 3*S.m ≤ S.growthC := (le_max_left _ _).trans (Nat.le_succ _)
  have hp := S.growthC_pos
  dsimp [growthA]
  nlinarith

theorem growthA_ge_four_b_sq (S : ScalarInstance) : 4*S.b*S.b ≤ S.growthA := by
  have hb : S.b ≤ S.growthC := (le_max_right _ _).trans (Nat.le_succ _)
  dsimp [growthA]
  nlinarith

theorem growth_factor_bound (S : ScalarInstance) (n : ℕ) :
    4*((S.iterate n).b*(S.iterate n).b) ≤ S.growthA^(2^n) := by
  rw [iterate_b]
  have ht : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  have hfour : 4 ≤ 4^(2^n) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) ht
  calc
    4*(S.b^(2^n)*S.b^(2^n)) ≤ 4^(2^n)*(S.b^(2^n)*S.b^(2^n)) :=
      Nat.mul_le_mul_right _ hfour
    _ = (4*S.b*S.b)^(2^n) := by simp only [mul_pow]; ring
    _ ≤ S.growthA^(2^n) := Nat.pow_le_pow_left S.growthA_ge_four_b_sq _

/-- A fully explicit size bound; no asymptotic or cover-existence hypothesis remains. -/
theorem iterate_three_m_bound (S : ScalarInstance) (n : ℕ) :
    3*(S.iterate n).m ≤ 2^(S.growthA^(2^n)) := by
  induction n with
  | zero =>
    simp only [iterate,pow_zero,pow_one]
    exact S.growthA_ge_three_m.trans (Nat.lt_two_pow_self.le)
  | succ n ih =>
    have hf := S.growth_factor_bound n
    have he : S.growthA^(2^(n+1)) = S.growthA^(2^n)*S.growthA^(2^n) := by
      rw [pow_succ,pow_mul,pow_two]
    calc
      3*(S.iterate (n+1)).m ≤ (3*(S.iterate n).m)^(4*((S.iterate n).b*(S.iterate n).b)) :=
        (S.iterate n).amplify_three_m_bound
      _ ≤ (2^(S.growthA^(2^n)))^(4*((S.iterate n).b*(S.iterate n).b)) :=
        Nat.pow_le_pow_left ih _
      _ = 2^(S.growthA^(2^n)*(4*((S.iterate n).b*(S.iterate n).b))) := (pow_mul 2 (S.growthA^(2^n)) (4*((S.iterate n).b*(S.iterate n).b))).symm
      _ ≤ 2^(S.growthA^(2^(n+1))) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [he]
        exact Nat.mul_le_mul_left _ hf

theorem iterate_vertexCount_bound (S : ScalarInstance) (n : ℕ) :
    (S.iterate n).vertexCount ≤ 2^(S.growthA^(2^n)) := by
  have hv := (S.iterate n).vertexCount_le_two_m
  have hm := S.iterate_three_m_bound n
  omega

#print axioms amplify_three_m_bound
#print axioms iterate_three_m_bound
#print axioms iterate_vertexCount_bound

end LiLi.Generalizations.BGS.ScalarInstance
