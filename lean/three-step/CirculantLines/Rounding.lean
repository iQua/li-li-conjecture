import CirculantLines.Weights
import CirculantLines.Network

/-!
Integral rounding of the translated words. All masses are stored as numerators.
The factor by which to divide them is 6m gcd(27,m−4).
-/
namespace CirculantLines

def divisor (m : ℤ) : ℤ := Int.gcd 27 (m-4)
def minCap (m : ℤ) := S m / divisor m

namespace Round

variable {m : ℤ}

def factor (m : ℤ) := 6*m*divisor m

theorem div_gap (m : ℤ) : divisor m ∣ m-4 := Int.gcd_dvd_right _ _
theorem div_27 (m : ℤ) : divisor m ∣ 27 := Int.gcd_dvd_left _ _

theorem div_S (m : ℤ) : divisor m ∣ S m := by
  rw [show S m = 27 + (m-4)*(4*m+9) by unfold S; ring]
  exact dvd_add (div_27 m) (dvd_mul_of_dvd_left (div_gap m) _)

theorem div_P (m : ℤ) : divisor m ∣ P m := by
  rw [show P m = S m - (m-4)*2 by unfold P S; ring]
  exact dvd_sub (div_S m) (dvd_mul_of_dvd_left (div_gap m) _)

theorem divisor_pos (m : ℤ) : 0 < divisor m := by
  have nn : 0 ≤ divisor m := Int.natCast_nonneg _
  have h := div_27 m
  by_contra! hz
  rw [show divisor m = 0 by omega] at h
  norm_num at h

theorem divisor_bound (hm : 5 ≤ m) : divisor m ≤ m-4 :=
  Int.le_of_dvd (by omega) (div_gap m)

theorem factor_pos (hm : 5 ≤ m) : 0 < factor m := by
  exact mul_pos (by omega) (divisor_pos m)

theorem minCap_mul (m : ℤ) : divisor m * minCap m = S m :=
  Int.mul_ediv_cancel' (div_S m)

theorem minCap_pos (hm : 5 ≤ m) : 0 < minCap m := by
  have a := (params m hm).2.1
  rw [← minCap_mul] at a
  exact pos_of_mul_pos_right a (divisor_pos m).le

theorem minCap_dvd {c : ℤ} (h : S m ∣ c * (m-4)) : minCap m ∣ c := by
  have h' : S m ∣ c*27 := by
    rw [show c*27 = c*S m - c*(m-4)*(4*m+9) by unfold S; ring]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left h _)
  apply Int.dvd_of_mul_dvd_mul_left (divisor_pos m).ne'
  rw [minCap_mul]
  rw [show divisor m * c = c*27*(Int.gcdA 27 (m-4)) + c*(m-4)*(Int.gcdB 27 (m-4))
    by unfold divisor; rw [Int.gcd_eq_gcd_ab]; ring]
  exact dvd_add (dvd_mul_of_dvd_left h' _) (dvd_mul_of_dvd_left h _)

theorem div_bill (m d j : ℤ) : factor m ∣ bill m d j := by
  unfold factor bill cap req
  split
  · exact mul_dvd_mul_left _ (div_S m)
  · exact mul_dvd_mul_left _ (div_P m)

theorem div_back (m i : ℤ) : factor m ∣ back m i := by
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (div_gap m)) _

private theorem period_factor (m : ℤ) : factor m ∣ 3*m*lap m := by
  have h : divisor m ∣ 4*m^2+5*m-3 := by
    rw [show 4*m^2+5*m-3 = 27*3 + (m-4)*(4*m+21) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (div_27 m) _) (dvd_mul_of_dvd_left (div_gap m) _)
  rw [show 3*m*lap m = 6*m*(4*m^2+5*m-3) by unfold lap; ring]
  exact mul_dvd_mul_left _ h

/-- Numerator of the upward rounding error in a cumulative first-row mass. -/
def err (m i : ℤ) := (-(i+1)*lap m) % factor m

theorem err_bounds (hm : 5 ≤ m) (i : ℤ) : 0 ≤ err m i ∧ err m i < factor m :=
  ⟨Int.emod_nonneg _ (factor_pos hm).ne',Int.emod_lt_of_pos _ (factor_pos hm)⟩

theorem err_add (m i : ℤ) : err m (i+3*m) = err m i := by
  unfold err
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  rw [show -(i+3*m+1)*lap m - -(i+1)*lap m = -(3*m*lap m) by ring]
  exact dvd_neg.mpr (period_factor m)

theorem err_before (m j a b : ℤ) : err m (before m j a - b) = err m (j-a-b) := by
  unfold before
  split
  · rw [show j+3*m-a-b=j-a-b+3*m by omega, err_add]
  · rfl

theorem err_before' (m j a : ℤ) : err m (before m j a) = err m (j-a) := by
  simpa using err_before m j a 0

theorem err_dvd (m i : ℤ) : factor m ∣ err m i + (i+1)*lap m := by
  rw [show err m i + (i+1)*lap m = err m i - (-(i+1)*lap m) by ring]
  apply Int.dvd_iff_emod_eq_zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  simp [err]

def q (m i : ℤ) := lap m + err m i - err m (i-1)
def f (m i : ℤ) := front m i + err m (i-(m-2)) - err m i
def raw (m j : ℤ) := swap m j + err m (j-(m-1)) + err m (j-2*m) +
    err m (j+1) + err m (j-m)
def k (m j : ℤ) := raw m j + (-raw m j) % factor m
def u (m i : ℤ) := max 0 (k m (after m i 1))
def v (m i : ℤ) := max 0 (-k m (after m i m))
def mid (m i : ℤ) := f m i - u m i - v m i

theorem div_q (m i : ℤ) : factor m ∣ q m i := by
  convert dvd_sub (err_dvd m i) (err_dvd m (i-1)) using 1
  unfold q
  ring

theorem div_f (m i : ℤ) : factor m ∣ f m i := by
  convert dvd_add (dvd_sub (div_bill m 1 i) (div_back m i))
    (dvd_sub (err_dvd m (i-(m-2))) (err_dvd m i)) using 1
  unfold f front
  ring

theorem div_k (m i : ℤ) : factor m ∣ k m i := by
  unfold k
  rw [show raw m i + -raw m i % factor m =
       -raw m i % factor m - -raw m i by ring]
  apply Int.dvd_iff_emod_eq_zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  simp

theorem div_u (m i : ℤ) : factor m ∣ u m i := by
  unfold u
  rw [max_def]
  split <;> first | exact div_k _ _ | exact dvd_zero _

theorem div_v (m i : ℤ) : factor m ∣ v m i := by
  unfold v
  rw [max_def]
  split <;> first | exact dvd_neg.mpr (div_k _ _) | exact dvd_zero _

theorem div_mid (m i : ℤ) : factor m ∣ mid m i :=
  dvd_sub (dvd_sub (div_f m i) (div_u m i)) (div_v m i)

end Round
end CirculantLines
