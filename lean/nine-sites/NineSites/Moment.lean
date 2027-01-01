import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The local obstruction

`r` is a symmetric matrix with constant diagonal `t`, for example a correlation matrix. The rows
of the metric cone are the expressions `rho t r i j k a b c`. Suppose that between six and nine
sites carry a matrix with all rows nonnegative and no entry equal to `t` or `-t`, and that every
proper subset of the sites has a law on signs with these correlations. Then the rows that
vanish at `r` do not determine `r` up to scaling. The second
solution comes from fourth moments.
-/
namespace NineSites.Mom
open Finset

def sg (b : Bool) : ℝ := if b then -1 else 1

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

variable {V : Type}

def rho (t : ℝ) (r : V → V → ℝ) (i j k : V) (a b c : Bool) : ℝ :=
  t + sg a * sg b * r i j + sg a * sg c * r i k + sg b * sg c * r j k

theorem rho_swap12 {t : ℝ} {r : V → V → ℝ} (hs : ∀ i j, r i j = r j i) (i j k : V) (a b c : Bool) :
    rho t r j i k b a c = rho t r i j k a b c := by unfold rho; rw [hs j i]; ring

theorem rho_swap23 {t : ℝ} {r : V → V → ℝ} (hs : ∀ i j, r i j = r j i) (i j k : V) (a b c : Bool) :
    rho t r i k j a c b = rho t r i j k a b c := by unfold rho; rw [hs k j]; ring

/-- Two vanishing rows on the same triple are the same row. -/
theorem same_signs {t x y z : ℝ} (hx : |x| < t) (hy : |y| < t) (hz : |z| < t) {a b c a' b' c' : Bool}
    (h : t + sg a * sg b * x + sg a * sg c * y + sg b * sg c * z = 0)
    (h' : t + sg a' * sg b' * x + sg a' * sg c' * y + sg b' * sg c' * z = 0) :
    sg a * sg b = sg a' * sg b' ∧ sg a * sg c = sg a' * sg c' ∧ sg b * sg c = sg b' * sg c' := by
  rw [abs_lt] at hx hy hz
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy; obtain ⟨hz1, hz2⟩ := hz
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp only [sg, Bool.false_eq_true, if_true, if_false] at h h' ⊢ <;>
    first
      | (refine ⟨?_, ?_, ?_⟩ <;> norm_num; done)
      | (exfalso; linarith)

variable [DecidableEq V]

theorem same_row {t : ℝ} {r : V → V → ℝ} (hs : ∀ i j, r i j = r j i)
    (hlt : ∀ i j, i ≠ j → |r i j| < t) {i j k i' j' k' : V} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (he : ({i', j', k'} : Finset V) = {i, j, k}) (hij' : i' ≠ j') (hik' : i' ≠ k')
    (hjk' : j' ≠ k') {a b c a' b' c' : Bool} (h : rho t r i j k a b c = 0)
    (h' : rho t r i' j' k' a' b' c' = 0) (s : ℝ) {h2 : V → V → ℝ} (hs2 : ∀ i j, h2 i j = h2 j i) :
    rho s h2 i' j' k' a' b' c' = rho s h2 i j k a b c := by
  have key : ∀ a' b' c', rho t r i j k a' b' c' = 0 →
      rho s h2 i j k a' b' c' = rho s h2 i j k a b c := by
    intro a' b' c' h'
    obtain ⟨e1, e2, e3⟩ := same_signs (hlt i j hij) (hlt i k hik) (hlt j k hjk) h h'
    unfold rho
    rw [e1, e2, e3]
  have hi : i' = i ∨ i' = j ∨ i' = k := by
    have : i' ∈ ({i, j, k} : Finset V) := he ▸ by simp
    simpa using this
  have hj : j' = i ∨ j' = j ∨ j' = k := by
    have : j' ∈ ({i, j, k} : Finset V) := he ▸ by simp
    simpa using this
  have hk : k' = i ∨ k' = j ∨ k' = k := by
    have : k' ∈ ({i, j, k} : Finset V) := he ▸ by simp
    simpa using this
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> first
      | exact absurd rfl hij'
      | exact absurd rfl hik'
      | exact absurd rfl hjk'
      | exact key _ _ _ h'
      | (rw [← rho_swap12 hs2]; exact key _ _ _ ((rho_swap12 hs _ _ _ _ _ _).trans h'))
      | (rw [← rho_swap23 hs2]; exact key _ _ _ ((rho_swap23 hs _ _ _ _ _ _).trans h'))
      | (rw [← rho_swap12 hs2, ← rho_swap23 hs2]
         exact key _ _ _ ((rho_swap23 hs _ _ _ _ _ _).trans
           ((rho_swap12 hs _ _ _ _ _ _).trans h')))
      | (rw [← rho_swap23 hs2, ← rho_swap12 hs2]
         exact key _ _ _ ((rho_swap12 hs _ _ _ _ _ _).trans
           ((rho_swap23 hs _ _ _ _ _ _).trans h')))
      | (rw [← rho_swap12 hs2, ← rho_swap23 hs2, ← rho_swap12 hs2]
         exact key _ _ _ ((rho_swap12 hs _ _ _ _ _ _).trans
           ((rho_swap23 hs _ _ _ _ _ _).trans ((rho_swap12 hs _ _ _ _ _ _).trans h'))))

/-! ### Laws -/
section Laws
variable [Fintype V]

/-- A law on signs with the correlations `r` on `A`. The total mass is the diagonal entry. -/
structure Law (r : V → V → ℝ) (A : Finset V) (p : (V → Bool) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  corr : ∀ i ∈ A, ∀ j ∈ A, ∑ x, p x * (sg (x i) * sg (x j)) = r i j

variable {t : ℝ} {r : V → V → ℝ} {A : Finset V} {p : (V → Bool) → ℝ}

theorem Law.mass (h : Law r A p) (hd : ∀ i, r i i = t) {i : V} (hi : i ∈ A) : ∑ x, p x = t := by
  rw [← hd i, ← h.corr i hi i hi]
  exact sum_congr rfl fun x _ => by rw [sg_mul_self, mul_one]

/-- A vanishing row vanishes pointwise on the support. -/
theorem Law.pointwise (h : Law r A p) (hd : ∀ i, r i i = t) {i j k : V} (hi : i ∈ A) (hj : j ∈ A)
    (hk : k ∈ A) {a b c : Bool} (h0 : rho t r i j k a b c = 0) (F : (V → Bool) → ℝ) :
    ∑ x, p x * (F x * (1 + sg a * sg b * (sg (x i) * sg (x j)) +
      sg a * sg c * (sg (x i) * sg (x k)) + sg b * sg c * (sg (x j) * sg (x k)))) = 0 := by
  have h1 : ∑ x, p x * (1 + sg a * sg b * (sg (x i) * sg (x j)) +
      sg a * sg c * (sg (x i) * sg (x k)) + sg b * sg c * (sg (x j) * sg (x k))) = 0 := by
    rw [← h0]
    unfold rho
    rw [← h.mass hd hi, ← h.corr i hi j hj, ← h.corr i hi k hk, ← h.corr j hj k hk]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (h.nonneg x) (by
    cases a <;> cases b <;> cases c <;> cases x i <;> cases x j <;> cases x k <;>
      norm_num [sg])).1 h1
  refine sum_eq_zero fun x hx => ?_
  have := h2 x hx
  calc _ = F x * (p x * (1 + sg a * sg b * (sg (x i) * sg (x j)) +
      sg a * sg c * (sg (x i) * sg (x k)) + sg b * sg c * (sg (x j) * sg (x k)))) := by ring
    _ = 0 := by rw [this, mul_zero]

/-- The fourth moment on `a, b, i, j`. -/
def M (a b : V) (p : (V → Bool) → ℝ) (i j : V) : ℝ :=
  ∑ x, p x * (sg (x a) * sg (x b) * (sg (x i) * sg (x j)))

theorem M_symm (a b : V) (p : (V → Bool) → ℝ) (i j : V) : M a b p i j = M a b p j i :=
  sum_congr rfl fun x _ => by ring

/-- A fourth moment over four sites containing a vanishing row is fixed by the correlations. -/
theorem Law.fourth (h : Law r A p) (hd : ∀ i, r i i = t) {i j k l : V} (hi : i ∈ A) (hj : j ∈ A)
    (hk : k ∈ A) (hl : l ∈ A) {a b c : Bool} (h0 : rho t r i j k a b c = 0) :
    ∑ x, p x * (sg (x i) * sg (x j) * (sg (x k) * sg (x l))) =
      -(sg a * sg b * (r k l + sg a * sg c * r i l + sg b * sg c * r j l)) := by
  have h1 := h.pointwise hd hi hj hk h0 fun x => sg (x k) * sg (x l)
  have h2 : ∀ x : V → Bool, p x * (sg (x k) * sg (x l) * (1 + sg a * sg b * (sg (x i) * sg (x j)) +
      sg a * sg c * (sg (x i) * sg (x k)) + sg b * sg c * (sg (x j) * sg (x k)))) =
      p x * (sg (x k) * sg (x l)) +
      sg a * sg b * (p x * (sg (x i) * sg (x j) * (sg (x k) * sg (x l)))) +
      sg a * sg c * (p x * (sg (x i) * sg (x l))) + sg b * sg c * (p x * (sg (x j) * sg (x l))) := by
    intro x
    have := sg_mul_self (x k)
    linear_combination (p x * sg a * sg c * sg (x i) * sg (x l) +
      p x * sg b * sg c * sg (x j) * sg (x l)) * this
  rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, h.corr k hk l hl, h.corr i hi l hl, h.corr j hj l hl] at h1
  have e := sg_mul_self a
  have e' := sg_mul_self b
  set S := ∑ x, p x * (sg (x i) * sg (x j) * (sg (x k) * sg (x l)))
  have h3 : sg a * sg b * (sg a * sg b * S) = S := by
    linear_combination (sg b * sg b * S) * e + S * e'
  rw [← h3, show sg a * sg b * S = -(r k l + sg a * sg c * r i l + sg b * sg c * r j l) by linarith]
  ring

/-- The equation for the fourth moments of one law. -/
theorem Law.eqn (h : Law r A p) (hd : ∀ i, r i i = t) {u v i j k : V} (hu : u ∈ A) (hv : v ∈ A)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) {a b c : Bool} (h0 : rho t r i j k a b c = 0) :
    rho (r u v) (M u v p) i j k a b c = 0 := by
  rw [← h.pointwise hd hi hj hk h0 fun x => sg (x u) * sg (x v)]
  unfold rho M
  rw [← h.corr u hu v hv]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

end Laws

end NineSites.Mom
