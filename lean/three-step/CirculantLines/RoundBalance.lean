import CirculantLines.Rounding

namespace CirculantLines.Round

variable {m i j : ℤ}

theorem q_pos (hm : 5 ≤ m) (i : ℤ) : 0 < q m i := by
  have h : factor m < lap m := by
    unfold factor lap
    nlinarith [mul_le_mul_of_nonneg_left (divisor_bound hm) (show 0 ≤ m by omega)]
  unfold q
  have a := err_bounds hm i
  have b := err_bounds hm (i-1)
  omega

theorem k_bounds (hm : 5 ≤ m) (j : ℤ) :
    swap m j ≤ k m j ∧ k m j < swap m j + 5*factor m := by
  have a := err_bounds hm (j-(m-1))
  have b := err_bounds hm (j-2*m)
  have c := err_bounds hm (j+1)
  have d := err_bounds hm (j-m)
  have l := Int.emod_nonneg (-raw m j) (factor_pos hm).ne'
  have h := Int.emod_lt_of_pos (-raw m j) (factor_pos hm)
  unfold k
  unfold raw at *
  omega

theorem mid_pos (hm : 5 ≤ m) (hi : i ∈ ix m) : 0 < mid m i := by
  have h : 6*factor m < cap m - (m-2)*lap m - (m-4)*major m := by
    unfold factor cap S lap major
    nlinarith [mul_le_mul_of_nonneg_left (divisor_bound hm) (show 0 ≤ m by omega)]
  have hh := h.trans_le (centre_bound m i hm (mem_ix.mp hi).1 (mem_ix.mp hi).2)
  have a := k_bounds hm (after m i 1)
  have b := k_bounds hm (after m i m)
  have c := err_bounds hm (i-(m-2))
  have d := err_bounds hm i
  unfold mid f u v
  unfold centre left right at hh
  omega

def preL (m j : ℤ) := f m (before m j 1) + f m (before m j (2*m+1)) +
    back m (before m j (m+1))
def preH (m j : ℤ) := f m (before m j m) + back m j + back m (before m j (2*m)) +
    q m (before m j (m-2)) + q m (before m j (2*m-1))

theorem div_preL (m j : ℤ) : factor m ∣ preL m j :=
  dvd_add (dvd_add (div_f _ _) (div_f _ _)) (div_back _ _)
theorem div_preH (m j : ℤ) : factor m ∣ preH m j :=
  dvd_add (dvd_add (dvd_add (dvd_add (div_f _ _) (div_back _ _))
    (div_back _ _)) (div_q _ _)) (div_q _ _)

private theorem err_plus (m j a : ℤ) :
    err m (before m j a + 1) = err m (j-a+1) := by
  simpa using err_before m j a (-1)

private theorem err_wrap (m i j : ℤ) (e : i+3*m = j) : err m i = err m j := by
  rw [← e, err_add]

/-- The exact cancellation for L before rounding the signed exchanges. -/
theorem rawL (hm : 5 ≤ m) (hj : j ∈ ix m) :
    preL m j - raw m j + raw m (before m j (m+1)) = bill m (m-1) j := by
  rw [← (balances m j hm (mem_ix.mp hj).1 (mem_ix.mp hj).2).1]
  simp only [preL,f,raw,balanceL,err_before,err_before',err_plus]
  rw [err_wrap m (j-(2*m+1)-(m-2)) (j+1) (by omega),
      err_wrap m (j-(m+1)-2*m) (j-1) (by omega)]
  ring_nf

/-- The two translated long slots of a first-row word are handled separately. -/
theorem rawH (hm : 5 ≤ m) (hj : j ∈ ix m) :
    preH m j + raw m j - raw m (before m j (m-1)) = bill m (m+1) j := by
  rw [← (balances m j hm (mem_ix.mp hj).1 (mem_ix.mp hj).2).2]
  simp only [preH,f,q,raw,balanceH,err_before,err_before',err_plus]
  rw [err_wrap m (j-(m-1)-2*m) (j+1) (by omega)]
  ring_nf

private theorem same_error (m a b : ℤ) (h : factor m ∣ raw m a - raw m b) :
    -raw m a % factor m = -raw m b % factor m := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show -raw m a - -raw m b = -(raw m a - raw m b) by ring]
  exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr h)

theorem balancedL (hm : 5 ≤ m) (hj : j ∈ ix m) :
    preL m j - k m j + k m (before m j (m+1)) = bill m (m-1) j := by
  have hr := rawL hm hj
  have h : factor m ∣ raw m j - raw m (before m j (m+1)) := by
    rw [show raw m j - raw m (before m j (m+1)) = preL m j - bill m (m-1) j by linarith]
    exact dvd_sub (div_preL _ _) (div_bill _ _ _)
  unfold k
  rw [same_error _ _ _ h]
  linarith

theorem balancedH (hm : 5 ≤ m) (hj : j ∈ ix m) :
    preH m j + k m j - k m (before m j (m-1)) = bill m (m+1) j := by
  have hr := rawH hm hj
  have h : factor m ∣ raw m j - raw m (before m j (m-1)) := by
    rw [show raw m j - raw m (before m j (m-1)) = bill m (m+1) j - preH m j by linarith]
    exact dvd_sub (div_bill _ _ _) (div_preH _ _)
  unfold k
  rw [same_error _ _ _ h]
  linarith

theorem balancedX (m j : ℤ) : f m j + back m j +
    ((m-2)*lap m + err m j - err m (j-(m-2))) = bill m 1 j := by
  unfold f front
  ring_nf

end CirculantLines.Round
