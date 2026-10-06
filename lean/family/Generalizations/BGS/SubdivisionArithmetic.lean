import Generalizations.BGS.PolylogGap
import Generalizations.BGS.Handshake
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Polynomial-girth subdivision arithmetic

These are numerical lemmas for the concrete subdivision operation. They do
not assert a graph construction. The graph module must supply its exact
vertex count, girth at least L, code and routing preservation.
-/

namespace LiLi.Generalizations.BGS.SubdivisionArithmetic

noncomputable def paddingExponent (β : ℝ) : ℝ := β/(1-β)
noncomputable def sizePower (β : ℝ) : ℝ := 1/(1-β)
noncomputable def sizeConstant (β : ℝ) : ℝ := 8*(2:ℝ)^paddingExponent β
noncomputable def subdivisionLength (n : ℕ) (β : ℝ) : ℕ :=
  2*Nat.ceil ((2*(n:ℝ))^paddingExponent β)

def subdivisionSize (n m L : ℕ) : ℕ := n+(L-1)*m

theorem paddingExponent_nonneg {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    0 ≤ paddingExponent β := div_nonneg hβ.le (by linarith)

theorem sizePower_ge_one {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    1 ≤ sizePower β := by
  apply (le_div_iff₀ (by linarith : 0 < 1-β)).mpr
  linarith

theorem paddingExponent_add_one {β : ℝ} (hβ1 : β < 1) :
    paddingExponent β + 1 = sizePower β := by
  dsimp [paddingExponent,sizePower]
  field_simp [ne_of_gt (show 0 < 1-β by linarith)]
  <;> ring

theorem subdivisionLength_even (n : ℕ) (β : ℝ) : Even (subdivisionLength n β) := by
  exact ⟨Nat.ceil ((2*(n:ℝ))^paddingExponent β),by dsimp [subdivisionLength]; omega⟩

theorem subdivisionLength_bounds {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) :
    2 ≤ subdivisionLength n β ∧
      (2*(n:ℝ))^paddingExponent β ≤ subdivisionLength n β ∧
      (subdivisionLength n β : ℝ) ≤ 4*(2*(n:ℝ))^paddingExponent β := by
  let x := (2*(n:ℝ))^paddingExponent β
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2*n by omega))
    (paddingExponent_nonneg hβ hβ1)
  have hceil := Nat.le_ceil x
  have hceil' := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have hp : 1 ≤ Nat.ceil x := by exact_mod_cast (hx.trans hceil)
  have hlen : (subdivisionLength n β : ℝ) = 2*(Nat.ceil x : ℝ) := by
    simp only [subdivisionLength,Nat.cast_mul,Nat.cast_ofNat,x]
  refine ⟨by change 2 ≤ 2*Nat.ceil x; omega,?_,?_⟩
  · rw [hlen]
    change x ≤ 2*(Nat.ceil x : ℝ)
    nlinarith
  · rw [hlen]
    change 2*(Nat.ceil x : ℝ) ≤ 4*x
    linarith

theorem subdivisionSize_le_two_nL {n m L : ℕ} (hL : 1 ≤ L) (hm : 2*m ≤ 3*n) :
    subdivisionSize n m L ≤ 2*n*L := by
  have hm' : m ≤ 2*n := by omega
  have hp := Nat.mul_le_mul_left (L-1) hm'
  have hs : L-1+1 = L := Nat.sub_add_cancel hL
  dsimp [subdivisionSize]
  nlinarith

theorem subdivisionSize_power_le_length {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2*m ≤ 3*n) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (subdivisionSize n m (subdivisionLength n β) : ℝ)^β ≤ subdivisionLength n β := by
  let L := subdivisionLength n β
  obtain ⟨hL,hlo,_⟩ := subdivisionLength_bounds hn hβ hβ1
  have hLp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by dsimp [L]; omega)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hsz : (subdivisionSize n m L : ℝ) ≤ (2*(n:ℝ))*L := by
    exact_mod_cast subdivisionSize_le_two_nL (show 1 ≤ L by dsimp [L]; omega) hm
  have he : paddingExponent β * (1-β) = β := by
    dsimp [paddingExponent]
    field_simp [ne_of_gt (show 0 < 1-β by linarith)]
  have hpow : (2*(n:ℝ))^β ≤ (L:ℝ)^(1-β) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlo (by linarith : 0 ≤ 1-β)
    rw [← Real.rpow_mul (by positivity),he] at h
    exact h
  calc
    (subdivisionSize n m L : ℝ)^β ≤ ((2*(n:ℝ))*(L:ℝ))^β :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hsz hβ.le
    _ = (2*(n:ℝ))^β * (L:ℝ)^β := Real.mul_rpow (by positivity) hLp.le
    _ ≤ (L:ℝ)^(1-β) * (L:ℝ)^β :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hLp.le _)
    _ = L := by rw [← Real.rpow_add hLp]; simp

theorem subdivisionSize_polynomial_bound {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2*m ≤ 3*n) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (subdivisionSize n m (subdivisionLength n β) : ℝ) ≤
      sizeConstant β * (n:ℝ)^sizePower β := by
  let L := subdivisionLength n β
  obtain ⟨hL,_,hup⟩ := subdivisionLength_bounds hn hβ hβ1
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsz : (subdivisionSize n m L : ℝ) ≤ 2*(n:ℝ)*L := by
    exact_mod_cast subdivisionSize_le_two_nL (show 1 ≤ L by dsimp [L]; omega) hm
  calc
    (subdivisionSize n m L : ℝ) ≤ 2*(n:ℝ)*(L:ℝ) := hsz
    _ ≤ 2*(n:ℝ)*(4*(2*(n:ℝ))^paddingExponent β) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    _ = sizeConstant β * (n:ℝ)^sizePower β := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hnp.le]
      rw [← paddingExponent_add_one hβ1,Real.rpow_add hnp,Real.rpow_one]
      dsimp [sizeConstant]
      ring

#print axioms subdivisionLength_bounds
#print axioms subdivisionSize_power_le_length
#print axioms subdivisionSize_polynomial_bound

end LiLi.Generalizations.BGS.SubdivisionArithmetic
