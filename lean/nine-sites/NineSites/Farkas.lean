import NineSites.Metric
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

set_option autoImplicit false

/-!
# Laws, cuts and separating functionals

If a matrix has no law on the sites in `A`, some quadratic form on `A` is nonpositive on all sign
vectors and positive at the matrix.
-/
namespace NineSites.Met
open Finset NineSites.Mom

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The quadratic form with coefficients `c` on the sites in `A`. -/
def form (A : Finset V) (c : V → V → ℝ) (r : V → V → ℝ) : ℝ := ∑ i ∈ A, ∑ j ∈ A, c i j * r i j

def cutM (x : V → Bool) (i j : V) : ℝ := sg (x i) * sg (x j)

omit [Fintype V] [DecidableEq V] in
theorem cutM_mat (x : V → Bool) : Mat 1 (cutM x) :=
  ⟨fun i j => mul_comm _ _, fun i => sg_mul_self _⟩

omit [Fintype V] [DecidableEq V] in
theorem cutM_nn (x : V → Bool) : Nn 1 (cutM x) := by
  intro i j k a b c
  unfold rho cutM
  cases a <;> cases b <;> cases c <;> cases x i <;> cases x j <;> cases x k <;> norm_num [sg]

theorem farkas {t : ℝ} (ht : 0 < t) {r : V → V → ℝ} (hd : ∀ i, r i i = t) {A : Finset V}
    (hA : A.Nonempty) (hno : ¬ ∃ p, Law r A p) :
    ∃ c : V → V → ℝ, (∀ x : V → Bool, form A c (cutM x) ≤ 0) ∧ 0 < form A c r := by
  classical
  obtain ⟨o, ho⟩ := hA
  let v : (V → Bool) → (A × A → ℝ) := fun x e => cutM x e.1 e.2
  let y : A × A → ℝ := fun e => r e.1 e.2 / t
  have hy : y ∉ convexHull ℝ (Set.range v) := by
    intro h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, w, hw, hw1, hy⟩ := h
    refine hno ⟨fun x => if x ∈ s then t * w x else 0, fun x => ?_, fun i hi j hj => ?_⟩
    · by_cases h : x ∈ s
      · rw [ite_eq_left h]; exact mul_nonneg ht.le (hw x h)
      · rw [ite_eq_right h]
    · have h1 := congrFun hy (⟨i, hi⟩, ⟨j, hj⟩)
      rw [s.affineCombination_eq_linear_combination v w hw1, Finset.sum_apply] at h1
      have h2 : r i j = t * ∑ x ∈ s, w x * cutM x i j := by
        have : ∑ x ∈ s, w x * cutM x i j = r i j / t := h1
        rw [this, mul_div_cancel₀ _ ht.ne']
      rw [h2, mul_sum]
      simp only [ite_mul, zero_mul]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun x _ => by unfold cutM; ring
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range v))
    ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed hy
  have hf : ∀ z : A × A → ℝ, f z = ∑ e, z e * f (Pi.single e 1) := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    refine sum_congr rfl fun e _ => ?_
    have : (Pi.single e (z e) : A × A → ℝ) = z e • (Pi.single e (1 : ℝ)) := by
      ext b; simp [Pi.single_apply]
    rw [this, map_smul, smul_eq_mul]
  let c : V → V → ℝ := fun i j =>
    (if h : i ∈ A ∧ j ∈ A then f (Pi.single (⟨i, h.1⟩, ⟨j, h.2⟩) 1) else 0) -
      if i = o ∧ j = o then u else 0
  have key : ∀ g : V → V → ℝ, form A c g = f (fun e => g e.1 e.2) - u * g o o := by
    intro g
    have e1 : form A c g = (∑ i ∈ A, ∑ j ∈ A,
        (if h : i ∈ A ∧ j ∈ A then f (Pi.single (⟨i, h.1⟩, ⟨j, h.2⟩) 1) else 0) * g i j) -
        ∑ i ∈ A, ∑ j ∈ A, (if i = o ∧ j = o then u else 0) * g i j := by
      unfold form
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [c]; ring
    have e2 : ∑ i ∈ A, ∑ j ∈ A, (if i = o ∧ j = o then u else 0) * g i j = u * g o o := by
      rw [sum_eq_single o, sum_eq_single o]
      · simp
      · intro j _ h; simp [h]
      · exact fun h => absurd ho h
      · intro i _ h; exact sum_eq_zero fun j _ => by simp [h]
      · exact fun h => absurd ho h
    rw [e1, e2, hf, Fintype.sum_prod_type, ← sum_coe_sort A]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_coe_sort A]
    refine sum_congr rfl fun j _ => ?_
    simp only [i.2, j.2, and_self, dite_true, Subtype.coe_eta]
    ring
  refine ⟨c, fun x => ?_, ?_⟩
  · rw [key]
    have := h1 (v x) (subset_convexHull ℝ _ ⟨x, rfl⟩)
    have e : cutM x o o = 1 := sg_mul_self _
    rw [e, mul_one]
    have e' : (fun e : A × A => cutM x e.1 e.2) = v x := rfl
    rw [e']; linarith
  · rw [key, hd]
    have e : (fun e : A × A => r e.1 e.2) = t • y := by
      funext e; simp only [y, Pi.smul_apply, smul_eq_mul]; rw [mul_div_cancel₀ _ ht.ne']
    rw [e, map_smul, smul_eq_mul]
    have := mul_lt_mul_of_pos_left h2 ht
    linarith

/-- A ray with a law on all sites is a cut. -/
theorem cut_of_law {n : ℕ} (h3 : 3 ≤ n) {t : ℝ} {r : Fin n → Fin n → ℝ} (hm : Mat t r)
    (hr : Cone.Ray (En n) univ (slack t r)) {p : (Fin n → Bool) → ℝ} (hp : Law r univ p) :
    ∃ x, Cone.zset univ (slack t r) = Cone.zset univ (slack 1 (cutM x)) := by
  classical
  obtain ⟨ht, _, _⟩ := (ray_iff h3 hm).1 hr
  have hmass := hp.mass hm.diag (mem_univ (⟨0, by omega⟩ : Fin n))
  obtain ⟨x, _, hx⟩ : ∃ x ∈ univ, 0 < p x := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    rw [hmass] at this
    linarith
  refine ⟨x, ?_⟩
  -- the value of a row is the average of its values at the cuts
  have hrow : ∀ q, slack t r q = ∑ y, p y * slack 1 (cutM y) q := by
    intro q
    simp only [slack, rho, cutM]
    rw [← hmass, ← hp.corr _ (mem_univ _) _ (mem_univ _), ← hp.corr _ (mem_univ _) _ (mem_univ _),
      ← hp.corr _ (mem_univ _) _ (mem_univ _)]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have hz : ∀ q ∈ univ, slack t r q = 0 → slack 1 (cutM x) q = 0 := by
    intro q _ h
    rw [hrow] at h
    have h0 : ∀ y ∈ univ, 0 ≤ p y * slack 1 (cutM y) q := fun y _ =>
      mul_nonneg (hp.nonneg y) (cutM_nn y _ _ _ _ _ _)
    exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg h0).1 h x (mem_univ x))).resolve_left hx.ne'
  obtain ⟨c, hc⟩ := hr.ray _ (slack_mem (cutM_mat x)) hz
  symm
  refine Cone.zset_of_mul ?_ hc
  by_contra h
  push Not at h
  exact one_ne_zero (slack_inj h3 (cutM_mat x) (funext fun q => h q (mem_univ q))).1

end NineSites.Met
