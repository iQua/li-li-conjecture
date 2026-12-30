import CirculantLines.Balance

namespace CirculantLines

def major (m : ℤ) := 12*m + 2*(8*m-3)*(m-1)
def f (m i : ℤ) := d m i + if i = 3*m-1 then 2 else 0

theorem budget (m : ℤ) (hm : 5 ≤ m) :
    (m-4)*major m < cap m - (m-2)*lap m := by
  unfold cap major S lap
  have h : 0 < 2*(19*m^2-37*m+6) := by nlinarith
  linarith

private theorem max_moves (a b v u : ℤ)
    (h1 : v ≤ u) (h2 : v + b ≤ u) (h3 : v + a ≤ u) (h4 : v + a + b ≤ u) :
    v + max 0 a + max 0 b ≤ u := by omega

set_option maxHeartbeats 6400000 in
theorem correction_bound (m i : ℤ) (hm : 5 ≤ m) (lo : 0 ≤ i) (hi : i < 3*m) :
    6*m*f m i + max 0 (k m (after m i 1)) + max 0 (-k m (after m i m)) ≤ major m := by
  have h : i ≤ m-2 ∨ i = m-1 ∨ (m ≤ i ∧ i ≤ 2*m-2) ∨
      i = 2*m-1 ∨ (2*m ≤ i ∧ i ≤ 3*m-2) ∨ i = 3*m-1 := by omega
  rcases h with h|h|h|h|h|h
  all_goals
    simp (disch := omega) only [f,d,k,after,major,ite_eq_left,ite_eq_right]
    apply max_moves
  all_goals
    first
    | (subst i; nlinarith)
    | (obtain ⟨h₁,h₂⟩ := h; nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h₁),
       mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h₂)])
    | nlinarith [mul_nonneg (sub_nonneg.mpr hm) lo, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h)]

theorem centre_bound (m i : ℤ) (hm : 5 ≤ m) (lo : 0 ≤ i) (hi : i < 3*m) :
    cap m - (m-2)*lap m - (m-4)*major m ≤ centre m i := by
  have hg : 0 < m-4 := by omega
  have h := mul_le_mul_of_nonneg_left (correction_bound m i hm lo hi) hg.le
  have hmul (x : ℤ) : (m-4)*max 0 x = max 0 ((m-4)*x) := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx, max_eq_right (mul_nonneg hg.le hx)]
    · rw [max_eq_left (by omega : x ≤ 0),max_eq_left (mul_nonpos_of_nonneg_of_nonpos hg.le
         (by omega : x ≤ 0)),mul_zero]
  rw [mul_add,mul_add,hmul,hmul,mul_neg] at h
  unfold centre left right swap front back
  unfold f at h
  by_cases ht : i = 3*m-1
  · simp only [ite_eq_left ht] at h
    rw [bill, ite_eq_right (by omega : ¬i+1 < 3*m), req, P]
    unfold cap S
    linarith
  · simp only [ite_eq_right ht] at h
    rw [bill, ite_eq_left (by omega : i+1 < 3*m)]
    linarith

theorem weights (m i : ℤ) (hm : 5 ≤ m) (lo : 0 ≤ i) (hi : i < 3*m) :
    0 ≤ left m i ∧ 0 < centre m i ∧ 0 ≤ right m i ∧ 0 ≤ back m i ∧
    (back m i = 0 ↔ i = 3*m-1) ∧
    left m i + centre m i + right m i + back m i + (m-2)*lap m = bill m 1 i := by
  have hg : 0 < m-4 := by omega
  have hb : 0 ≤ back m i ∧ (back m i = 0 ↔ i = 3*m-1) := by
    unfold back
    by_cases ht : i = 3*m-1
    · rw [ht,wrap_d m hm]
      simp
    · have hd := pos_d m i hm lo (by omega)
      have hv : 0 < 6*m*(m-4)*d m i := by positivity
      exact ⟨hv.le, iff_of_false hv.ne' ht⟩
  refine ⟨le_max_left _ _, ?_, le_max_left _ _, hb.1, hb.2, ?_⟩
  · linarith [centre_bound m i hm lo hi,budget m hm]
  · unfold centre front
    ring

end CirculantLines
