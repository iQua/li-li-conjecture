import NineSites.CensusKey
import Mathlib.Analysis.Convex.Extreme

set_option autoImplicit false

/-!
# The metric polytope and the metric cone

The definitions are independent of the rest. The vertices of the polytope correspond to the
zero sets of the extreme rays of the cone over it. The extreme rays of the metric cone correspond to
the zero sets joined to the cut with all signs equal, which is the origin.
-/
namespace NineSites

/-- The metric polytope: semimetrics for which every triangle has perimeter at most two. -/
def metricPolytope (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {d | Semimetric d ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i j + d j k + d i k ≤ 2}

/-- The metric cone: all semimetrics. -/
def metricCone (n : ℕ) : Set (Fin n → Fin n → ℝ) := {d | Semimetric d}

/-- The half-line from the origin through `d`. -/
def halfLine {n : ℕ} (d : Fin n → Fin n → ℝ) : Set (Fin n → Fin n → ℝ) :=
  {e | ∃ c : ℝ, 0 ≤ c ∧ e = c • d}

/-- The extreme rays of a cone: the half-lines from the origin that are extreme subsets. -/
def extremeRays {n : ℕ} (C : Set (Fin n → Fin n → ℝ)) : Set (Set (Fin n → Fin n → ℝ)) :=
  {F | IsExtreme ℝ C F ∧ ∃ d, d ≠ 0 ∧ F = halfLine d}

/-- A permutation `π` of the sites together with a switching: the distance between sites with
different signs is replaced by its complement to one. -/
def move {n : ℕ} (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) (d : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ := fun i j => if σ i = σ j then d (π i) (π j) else 1 - d (π i) (π j)

namespace Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-- A small multiple of `w` stays below `x`. -/
theorem exists_small {J : Type} [Finite J] {x w : J → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, x j = 0 → w j = 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * |w j| ≤ x j := by
  have : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j, ε * |w j| ≤ x j := by
    rw [Filter.eventually_all]
    intro j
    rcases (hx j).eq_or_lt with h0 | hlt
    · refine Filter.Eventually.of_forall fun ε => ?_
      rw [h j h0.symm, ← h0]; simp
    · have ht : Filter.Tendsto (fun ε : ℝ => ε * |w j|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have : Filter.Tendsto (fun ε : ℝ => ε * |w j|) (nhds 0) (nhds (0 * |w j|)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (ht.eventually (gt_mem_nhds hlt)).mono fun ε h => h.le
  obtain ⟨ε, h2, h3⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

theorem le_of_small {ε a b s : ℝ} (h : ε * |b| ≤ a) (hs : |s| = ε) : 0 ≤ a + s * b := by
  have h1 : -(s * b) ≤ |s| * |b| := by rw [← abs_mul]; exact neg_le_abs _
  rw [hs] at h1
  linarith

/-! ### Vertices -/

/-- The centered matrix of a semimetric. -/
def centered (d : Fin 9 → Fin 9 → ℝ) : Fin 9 → Fin 9 → ℝ := fun i j => 1 - 2 * d i j

theorem centered_inj {d e : Fin 9 → Fin 9 → ℝ} (h : centered d = centered e) : d = e := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [centered] at this
  linarith

theorem centered_mat {d : Fin 9 → Fin 9 → ℝ} : Mat 1 (centered d) ↔ (∀ i, d i i = 0) ∧ ∀ i j, d i j = d j i := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have := h2 i; simp only [centered] at this; linarith
    · have := h1 i j; simp only [centered] at this; linarith
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => by simp only [centered, h2 i j], fun i => by simp only [centered, h1 i]; ring⟩

theorem mem_polytope {d : Fin 9 → Fin 9 → ℝ} :
    d ∈ metricPolytope 9 ↔ Mat 1 (centered d) ∧ ∀ q, 0 ≤ slack 1 (centered d) q := by
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨centered_mat.2 ⟨h.self, h.symm⟩, ?_⟩
    rintro ⟨⟨i, j, k, b, c⟩, hij, hjk⟩
    have hij : i < j := hij
    have hjk : j < k := hjk
    have h1 := hp i j k hij.ne hjk.ne (hij.trans hjk).ne
    have h2 := h.tri i j k
    have h3 := h.tri i k j
    have h4 := h.tri j i k
    rw [h.symm k j] at h3
    rw [h.symm j i] at h4
    show 0 ≤ rho 1 (centered d) i j k false b c
    cases b <;> cases c <;> simp only [rho, centered, Mom.sg] <;> norm_num <;> linarith
  · rintro ⟨hm, h⟩
    have hn := nn_of_slack (by norm_num) hm h
    obtain ⟨h1, h2⟩ := centered_mat.1 hm
    refine ⟨⟨h1, h2, fun i j k => ?_⟩, fun i j k _ _ _ => ?_⟩
    · have := hn.2 i j k false true false
      simp only [rho, centered, Mom.sg] at this
      norm_num at this
      linarith
    · have := hn.2 i j k false false false
      simp only [rho, centered, Mom.sg] at this
      norm_num at this
      linarith

theorem slack_centered_line (d e : Fin 9 → Fin 9 → ℝ) (s : ℝ) (q : RowT 9) :
    slack 1 (centered fun i j => d i j - s / 2 * e i j) q =
      slack 1 (centered d) q + s * slack 0 e q := by
  simp only [slack, rho, centered]; ring

/-- The vertices of the polytope are the extreme rays of the cone over it. -/
theorem vertex_iff {d : Fin 9 → Fin 9 → ℝ} : d ∈ (metricPolytope 9).extremePoints ℝ ↔
    Mat 1 (centered d) ∧ Cone.Ray (En 9) univ (slack 1 (centered d)) := by
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hd, hext⟩
    obtain ⟨hm, hn⟩ := mem_polytope.1 hd
    refine ⟨hm, slack_mem hm, fun q _ => hn q, ?_, ?_⟩
    · by_contra h0
      push Not at h0
      have := (slack_inj (by norm_num) hm (funext fun q => h0 q (mem_univ q))).1
      norm_num at this
    · intro y hy h0
      obtain ⟨s, h, hh, rfl⟩ := mem_En.1 hy
      set e : Fin 9 → Fin 9 → ℝ := fun i j => h i j - s * centered d i j with he
      have hem : Mat 0 e := ⟨fun i j => by simp only [he, hh.symm i j, hm.symm i j],
        fun i => by simp only [he, hh.diag, hm.diag]; ring⟩
      have hes : ∀ q, slack 0 e q = slack s h q - s * slack 1 (centered d) q := fun q => by
        simp only [slack, rho, he]; ring
      obtain ⟨ε, hε, hsm⟩ := exists_small (w := slack 0 e) hn fun q h1 => by
        rw [hes, h0 q (mem_univ q) h1, h1]; ring
      have hmem : ∀ u : ℝ, |u| = ε → (fun i j => d i j - u / 2 * e i j) ∈ metricPolytope 9 := by
        intro u hu
        obtain ⟨h1, h2⟩ := centered_mat.1 hm
        refine mem_polytope.2 ⟨centered_mat.2 ⟨fun i => ?_, fun i j => ?_⟩, fun q => ?_⟩
        · show d i i - u / 2 * e i i = 0
          rw [h1, hem.diag]; ring
        · show d i j - u / 2 * e i j = d j i - u / 2 * e j i
          rw [h2 i j, hem.symm i j]
        · rw [slack_centered_line]; exact le_of_small (hsm q) hu
      have h2 := hext _ (hmem ε (abs_of_pos hε)) _ (hmem (-ε) (by rw [abs_neg, abs_of_pos hε]))
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          funext i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
      have h3 : ∀ i j, e i j = 0 := fun i j => by
        have h4 : d i j - ε / 2 * e i j = d i j := congrFun (congrFun h2 i) j
        have h5 : ε * e i j = 0 := by linarith
        exact (mul_eq_zero.1 h5).resolve_left hε.ne'
      refine ⟨s, fun q _ => ?_⟩
      have h4 := hes q
      have h5 : slack 0 e q = 0 := by simp only [slack, rho, h3]; ring
      linarith
  · rintro ⟨hm, hr⟩
    refine ⟨mem_polytope.2 ⟨hm, fun q => hr.nonneg q (mem_univ q)⟩, ?_⟩
    rintro d1 h1 d2 h2 ⟨a, b, ha, hb, hab, e⟩
    obtain ⟨hm1, hn1⟩ := mem_polytope.1 h1
    obtain ⟨-, hn2⟩ := mem_polytope.1 h2
    have hs : ∀ q, slack 1 (centered d) q =
        a * slack 1 (centered d1) q + b * slack 1 (centered d2) q := fun q => by
      have hb' : b = 1 - a := by linarith
      rw [← e]
      simp only [slack, rho, centered, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb']
      ring
    obtain ⟨c, hc⟩ := hr.ray _ (slack_mem hm1) fun q _ h0 => by
      have h3 := hs q
      rw [h0] at h3
      have h4 := mul_nonneg ha.le (hn1 q)
      have h5 := mul_nonneg hb.le (hn2 q)
      have h6 : a * slack 1 (centered d1) q = 0 := by linarith
      exact (mul_eq_zero.1 h6).resolve_left ha.ne'
    have h0 : slack (1 - c * 1) (fun i j => centered d1 i j - c * centered d i j) = 0 := by
      funext q
      have := hc q (mem_univ _)
      simp only [slack, rho] at this ⊢
      show _ = (0 : ℝ)
      linear_combination this
    obtain ⟨h3, h4⟩ := slack_inj (by norm_num) ⟨fun i j => by rw [hm1.symm i j, hm.symm i j],
      fun i => by rw [hm1.diag, hm.diag]⟩ h0
    have h5 : c = 1 := by linarith
    refine centered_inj (funext fun i => funext fun j => ?_)
    have := h4 i j
    rw [h5] at this
    linarith

/-- The zero sets of all extreme rays of the cone over the polytope. -/
def Zeros : Set (Finset (RowT 9)) := {Z | ∃ v, Cone.Ray (En 9) univ v ∧ zset univ v = Z}

theorem Ray.scale {v : RowT 9 → ℝ} (hv : Cone.Ray (En 9) univ v) {c : ℝ} (hc : 0 < c) :
    Cone.Ray (En 9) univ (fun q => c * v q) := by
  refine ⟨Submodule.smul_mem _ c hv.mem, fun q hq => mul_nonneg hc.le (hv.nonneg q hq), ?_,
    fun y hy h0 => ?_⟩
  · obtain ⟨q, hq, hne⟩ := hv.ne
    exact ⟨q, hq, mul_ne_zero hc.ne' hne⟩
  · obtain ⟨a, ha⟩ := hv.ray y hy fun q hq h2 => h0 q hq (by rw [h2, mul_zero])
    exact ⟨a / c, fun q hq => by rw [ha q hq]; field_simp⟩

/-- Every zero set belongs to exactly one vertex. -/
theorem vertices_bij : Set.BijOn (fun d => zset univ (slack 1 (centered d)))
    ((metricPolytope 9).extremePoints ℝ) Zeros := by
  refine ⟨fun d hd => ⟨_, (vertex_iff.1 hd).2, rfl⟩, fun d hd e he h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := vertex_iff.1 hd
    obtain ⟨h3, h4⟩ := vertex_iff.1 he
    obtain ⟨c, -, h5, h6⟩ := ray_eq h3 h1 h4 h2 h
    refine centered_inj (funext fun i => funext fun j => ?_)
    rw [h6, ← mul_one c, ← h5, one_mul]
  · rintro Z ⟨v, hv, rfl⟩
    obtain ⟨t, r, hr, rfl⟩ := mem_En.1 hv.mem
    have ht := ((ray_iff (by norm_num) hr).1 hv).1
    have hc : centered (fun i j => (1 - r i j / t) / 2) = fun i j => t⁻¹ * r i j := by
      funext i j; simp only [centered]; field_simp; ring
    have h1 : slack 1 (centered fun i j => (1 - r i j / t) / 2) = fun q => t⁻¹ * slack t r q := by
      rw [hc, ← slack_smul, inv_mul_cancel₀ ht.ne']
    refine ⟨fun i j => (1 - r i j / t) / 2, vertex_iff.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hc]
      exact ⟨fun i j => congrArg (t⁻¹ * ·) (hr.symm i j), fun i => by
        show t⁻¹ * r i i = 1
        rw [hr.diag, inv_mul_cancel₀ ht.ne']⟩
    · rw [h1]
      exact Ray.scale hv (inv_pos.2 ht)
    · simp only [h1]
      ext q
      rw [mem_zero, mem_zero]
      simp [ht.ne']

/-! ### Extreme rays of the metric cone -/

/-- The values of a symmetric matrix on the rows. On the rows that vanish at the origin they are
twice the defects of the triangle inequalities. -/
def defect (d : Fin 9 → Fin 9 → ℝ) : RowT 9 → ℝ := slack 0 fun i j => -2 * d i j

/-- Symmetric with zero diagonal. -/
def Sym0 (d : Fin 9 → Fin 9 → ℝ) : Prop := (∀ i, d i i = 0) ∧ ∀ i j, d i j = d j i

theorem Sym0.mat {d : Fin 9 → Fin 9 → ℝ} (h : Sym0 d) : Mat 0 fun i j => -2 * d i j :=
  ⟨fun i j => by rw [h.2 i j], fun i => by rw [h.1 i, mul_zero]⟩

theorem Sym0.comb {d e : Fin 9 → Fin 9 → ℝ} (hd : Sym0 d) (he : Sym0 e) (a b : ℝ) :
    Sym0 fun i j => a * d i j + b * e i j :=
  ⟨fun i => by show a * d i i + b * e i i = 0; rw [hd.1, he.1]; ring, fun i j => by
    show a * d i j + b * e i j = a * d j i + b * e j i; rw [hd.2 i j, he.2 i j]⟩

theorem Sym0.mem {d : Fin 9 → Fin 9 → ℝ} (h : Sym0 d) : defect d ∈ En 9 := slack_mem h.mat

/-- Every triangle inequality is a row that vanishes at the origin. -/
theorem exists_defect {i j k : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ q ∈ base0, ∀ d, Sym0 d → defect d q = 2 * (d i j + d j k - d i k) := by
  obtain ⟨q, hq⟩ := exists_row hij hik hjk false true false
  refine ⟨q, mem_zero.2 ?_, fun d hd => ?_⟩
  · rw [hq 1 _ oneM_mat.symm]; simp [rho, oneM, Mom.sg]
  · rw [defect, hq 0 _ hd.mat.symm]; simp only [rho, Mom.sg]; norm_num; ring

/-- Every row that vanishes at the origin is a triangle inequality. -/
theorem defect_eq {q : RowT 9} (h : q ∈ base0) : ∃ i j k : Fin 9, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ d, Sym0 d → defect d q = 2 * (d i j + d j k - d i k) := by
  obtain ⟨⟨i, j, k, b, c⟩, hij, hjk⟩ := q
  have hij : i < j := hij
  have hjk : j < k := hjk
  have hik := hij.trans hjk
  have h1 : rho 1 oneM i j k false b c = 0 := mem_zero.1 h
  have h2 : ∀ d, defect d ⟨(i, j, k, b, c), hij, hjk⟩ = rho 0 (fun i j => -2 * d i j) i j k false b c :=
    fun _ => rfl
  cases b <;> cases c
  · exfalso; simp only [rho, oneM, Mom.sg] at h1; norm_num at h1
  · refine ⟨i, k, j, hik.ne, hij.ne, hjk.ne', fun d hd => ?_⟩
    rw [h2, hd.2 k j]; simp only [rho, Mom.sg]; norm_num; ring
  · refine ⟨i, j, k, hij.ne, hik.ne, hjk.ne, fun d hd => ?_⟩
    rw [h2]; simp only [rho, Mom.sg]; norm_num; ring
  · refine ⟨j, i, k, hij.ne', hjk.ne, hik.ne, fun d hd => ?_⟩
    rw [h2, hd.2 j i]; simp only [rho, Mom.sg]; norm_num; ring

theorem mem_cone {d : Fin 9 → Fin 9 → ℝ} :
    d ∈ metricCone 9 ↔ Sym0 d ∧ ∀ q ∈ base0, 0 ≤ defect d q := by
  constructor
  · intro h
    have h : Semimetric d := h
    refine ⟨⟨h.self, h.symm⟩, fun q hq => ?_⟩
    obtain ⟨i, j, k, -, -, -, e⟩ := defect_eq hq
    rw [e d ⟨h.self, h.symm⟩]
    have := h.tri i j k
    linarith
  · rintro ⟨hs, h⟩
    have key : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i k ≤ d i j + d j k := fun i j k h1 h2 h3 => by
      obtain ⟨q, hq, e⟩ := exists_defect h1 h2 h3
      have := h q hq
      rw [e d hs] at this
      linarith
    refine ⟨hs.1, hs.2, fun i j k => ?_⟩
    by_cases h1 : i = j
    · rw [h1, hs.1]; linarith
    by_cases h3 : j = k
    · rw [h3, hs.1]; linarith
    by_cases h2 : i = k
    · subst h2
      obtain ⟨m, hm1, hm2⟩ := exists_two (by norm_num : 3 ≤ 9) i j
      have h4 := key i j m h1 hm1 hm2
      have h5 := key j i m h3 hm2 hm1
      rw [hs.1, hs.2 j i]
      rw [hs.2 j i] at h5
      linarith
    · exact key i j k h1 h2 h3

/-- The defects determine the matrix. -/
theorem defect_inj {d : Fin 9 → Fin 9 → ℝ} (hd : Sym0 d) (h : ∀ q ∈ base0, defect d q = 0) : d = 0 := by
  have key : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i k = d i j + d j k := fun i j k h1 h2 h3 => by
    obtain ⟨q, hq, e⟩ := exists_defect h1 h2 h3
    have := h q hq
    rw [e d hd] at this
    linarith
  funext i j
  show d i j = 0
  by_cases hij : i = j
  · rw [hij]; exact hd.1 j
  · obtain ⟨m, hm1, hm2⟩ := exists_two (by norm_num : 3 ≤ 9) i j
    have h1 := key m i j hm1.symm hm2.symm hij
    have h2 := key m j i hm2.symm hm1.symm (Ne.symm hij)
    rw [hd.2 j i] at h2
    linarith

theorem defect_comb (d e : Fin 9 → Fin 9 → ℝ) (a b : ℝ) (q : RowT 9) :
    defect (fun i j => a * d i j + b * e i j) q = a * defect d q + b * defect e q := by
  simp only [defect, slack, rho]; ring

/-- Every vector agrees with a matrix on the rows that vanish at the origin. -/
theorem exists_defects {y : RowT 9 → ℝ} (hy : y ∈ En 9) :
    ∃ e, Sym0 e ∧ ∀ q ∈ base0, y q = defect e q := by
  obtain ⟨s, h, hh, rfl⟩ := mem_En.1 hy
  refine ⟨fun i j => (s - h i j) / 2, ⟨fun i => by
      show (s - h i i) / 2 = 0
      rw [hh.diag]; ring, fun i j => congrArg (fun u => (s - u) / 2) (hh.symm i j)⟩,
    fun q hq => ?_⟩
  have h1 : slack 1 oneM q = 0 := mem_zero.1 hq
  simp only [defect, slack, rho, oneM] at h1 ⊢
  linear_combination s * h1

theorem Ray.congr' {W : Finset (RowT 9)} {x y : RowT 9 → ℝ} (h : Cone.Ray (En 9) W x) (hy : y ∈ En 9)
    (e : ∀ q ∈ W, x q = y q) : Cone.Ray (En 9) W y := by
  refine ⟨hy, fun q hq => by rw [← e q hq]; exact h.nonneg q hq, ?_, fun w hw h0 => ?_⟩
  · obtain ⟨q, hq, hne⟩ := h.ne
    exact ⟨q, hq, by rw [← e q hq]; exact hne⟩
  · obtain ⟨a, ha⟩ := h.ray w hw fun q hq h1 => h0 q hq (by rw [← e q hq]; exact h1)
    exact ⟨a, fun q hq => by rw [ha q hq, e q hq]⟩

theorem mul_of_ray {d e : Fin 9 → Fin 9 → ℝ} (hd : Cone.Ray (En 9) base0 (defect d)) (hds : Sym0 d)
    (he : Sym0 e) (h : ∀ q ∈ base0, defect d q = 0 → defect e q = 0) : ∃ c : ℝ, e = c • d := by
  obtain ⟨c, hc⟩ := hd.ray _ he.mem h
  refine ⟨c, ?_⟩
  have hs := he.comb hds 1 (-c)
  have h1 := defect_inj hs fun q hq => by rw [defect_comb, hc q hq]; ring
  funext i j
  have := congrFun (congrFun h1 i) j
  simp only [Pi.zero_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

theorem halfLine_self {d : Fin 9 → Fin 9 → ℝ} : d ∈ halfLine d := ⟨1, zero_le_one, (one_smul ℝ d).symm⟩

/-- The extreme rays of the metric cone are the rays of the tangent cone at the origin. -/
theorem extremeRays_iff {F : Set (Fin 9 → Fin 9 → ℝ)} : F ∈ extremeRays (metricCone 9) ↔
    ∃ d, Sym0 d ∧ Cone.Ray (En 9) base0 (defect d) ∧ F = halfLine d := by
  constructor
  · rintro ⟨hF, d, hd0, rfl⟩
    obtain ⟨hs, hn⟩ := mem_cone.1 (hF.subset halfLine_self)
    refine ⟨d, hs, ⟨hs.mem, hn, ?_, fun y hy h0 => ?_⟩, rfl⟩
    · by_contra h
      push Not at h
      exact hd0 (defect_inj hs h)
    · obtain ⟨e, he, hye⟩ := exists_defects hy
      obtain ⟨ε, hε, hsm⟩ := exists_small (J := base0) (x := fun q => defect d q)
        (w := fun q => defect e q) (fun q => hn q q.2) fun q h1 => by
          rw [← hye q q.2]; exact h0 q q.2 h1
      have hmem : ∀ u : ℝ, |u| = ε → (fun i j => 1 * d i j + u * e i j) ∈ metricCone 9 := by
        intro u hu
        refine mem_cone.2 ⟨hs.comb he 1 u, fun q hq => ?_⟩
        rw [defect_comb, one_mul]
        exact le_of_small (hsm ⟨q, hq⟩) hu
      obtain ⟨c, -, hc⟩ := hF.left_mem_of_mem_openSegment (hmem ε (abs_of_pos hε))
        (hmem (-ε) (by rw [abs_neg, abs_of_pos hε])) halfLine_self
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          funext i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
      refine ⟨(c - 1) / ε, fun q hq => ?_⟩
      have h1 : (fun i j => 1 * d i j + ε * e i j) = fun i j => c * d i j + 0 * e i j := by
        rw [hc]; funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have h2 := congrArg (fun f => defect f q) h1
      simp only [defect_comb] at h2
      rw [hye q hq]
      field_simp
      linarith
  · rintro ⟨d, hs, hr, rfl⟩
    have hd : d ∈ metricCone 9 := mem_cone.2 ⟨hs, hr.nonneg⟩
    refine ⟨⟨?_, ?_⟩, d, ?_, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      have e : c • d = fun i j => c * d i j + 0 * d i j := by
        funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      refine mem_cone.2 ⟨hs.comb hs c 0, fun q hq => ?_⟩
      rw [defect_comb]
      have := mul_nonneg hc (hr.nonneg q hq)
      linarith
    · rintro x hx y hy z ⟨c, hc, rfl⟩ ⟨a, b, ha, hb, -, e⟩
      obtain ⟨hxs, hxn⟩ := mem_cone.1 hx
      obtain ⟨hys, hyn⟩ := mem_cone.1 hy
      have h1 : ∀ q, a * defect x q + b * defect y q = c * defect d q := fun q => by
        have h2 : (fun i j => a * x i j + b * y i j) = fun i j => c * d i j + 0 * d i j := by
          funext i j
          have := congrFun (congrFun e i) j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [this]; ring
        have h3 := congrArg (fun f => defect f q) h2
        simp only [defect_comb] at h3
        linarith
      obtain ⟨c', hc'⟩ := mul_of_ray hr hs hxs fun q hq h0 => by
        have h2 := h1 q
        rw [h0, mul_zero] at h2
        have h4 := mul_nonneg ha.le (hxn q hq)
        have h5 := mul_nonneg hb.le (hyn q hq)
        have h6 : a * defect x q = 0 := by linarith
        exact (mul_eq_zero.1 h6).resolve_left ha.ne'
      refine ⟨c', ?_, hc'⟩
      obtain ⟨q, hq, hne⟩ := hr.ne
      have hpos : 0 < defect d q := lt_of_le_of_ne (hr.nonneg q hq) hne.symm
      have h2 := hxn q hq
      have h3 : x = fun i j => c' * d i j + 0 * d i j := by
        rw [hc']; funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h3, defect_comb, zero_mul, add_zero] at h2
      exact nonneg_of_mul_nonneg_left h2 hpos
    · rintro rfl
      obtain ⟨q, -, hne⟩ := hr.ne
      refine hne ?_
      simp [defect, slack, rho]

theorem base0_sub (y : RowT 9 → ℝ) : zset base0 y = base0 ∩ zset univ y :=
  zset_trace (subset_univ _) y

/-- A relation that is a bijection preserves the number of elements. -/
theorem ncard_of_rel {α β : Type} {A : Set α} {B : Set β} (R : α → β → Prop)
    (h1 : ∀ a ∈ A, ∃ b ∈ B, R a b) (h2 : ∀ b ∈ B, ∃ a ∈ A, R a b)
    (h3 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, R a b → R a' b → a = a')
    (h4 : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, R a b → R a b' → b = b') : A.ncard = B.ncard := by
  choose f hf hR using h1
  refine Set.ncard_congr f hf (fun a a' ha ha' e => ?_) fun b hb => ?_
  · exact h3 a ha a' ha' _ (hf a ha) (hR a ha) (e ▸ hR a' ha')
  · obtain ⟨a, ha, h⟩ := h2 b hb
    exact ⟨a, ha, h4 a ha _ (hf a ha) b hb (hR a ha) h⟩

/-- **The extreme rays of the metric cone correspond to the neighbors of the origin.** -/
theorem rays_card : (extremeRays (metricCone 9)).ncard = {Z | Z ∈ Zeros ∧ Joined Z}.ncard := by
  have hbase : base0 = zset univ (slack 1 oneM) := rfl
  refine ncard_of_rel (fun F Z => ∃ d, Sym0 d ∧ Cone.Ray (En 9) base0 (defect d) ∧ F = halfLine d ∧
    base0 ∩ Z = zset base0 (defect d)) ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨d, hs, hr, rfl⟩ := extremeRays_iff.1 hF
    obtain ⟨m, h1, h2, h3⟩ := one_ray.pivot (t := defect d) hr
    exact ⟨_, ⟨⟨_, h1, rfl⟩, (joined_iff _).2 h2⟩, d, hs, hr, rfl, h3⟩
  · rintro _ ⟨⟨v, hv, rfl⟩, hj⟩
    have h1 : Cone.Ray (En 9) base0 v := one_ray.tangent hv ((joined_iff v).1 hj)
    obtain ⟨e, he, hve⟩ := exists_defects hv.mem
    have h2 := Ray.congr' h1 he.mem hve
    refine ⟨_, extremeRays_iff.2 ⟨e, he, h2, rfl⟩, e, he, h2, rfl, ?_⟩
    rw [← base0_sub]
    ext q
    rw [mem_zset, mem_zset]
    exact and_congr_right fun hq => by rw [hve q hq]
  · rintro _ - _ - Z - ⟨d, hs, hr, rfl, h1⟩ ⟨e, he, hr', rfl, h2⟩
    have h3 : ∀ q ∈ base0, defect d q = 0 → defect e q = 0 := fun q hq h0 =>
      (mem_zset.1 (h2 ▸ h1.symm ▸ mem_zset.2 ⟨hq, h0⟩ : q ∈ zset base0 (defect e))).2
    have h4 : ∀ q ∈ base0, defect e q = 0 → defect d q = 0 := fun q hq h0 =>
      (mem_zset.1 (h1 ▸ h2.symm ▸ mem_zset.2 ⟨hq, h0⟩ : q ∈ zset base0 (defect d))).2
    have h5 := extremeRays_iff.2 ⟨d, hs, hr, rfl⟩
    have h6 := extremeRays_iff.2 ⟨e, he, hr', rfl⟩
    -- each generates the other
    have key : ∀ {d e : Fin 9 → Fin 9 → ℝ}, Sym0 d → Sym0 e → Cone.Ray (En 9) base0 (defect d) →
        Cone.Ray (En 9) base0 (defect e) → (∀ q ∈ base0, defect d q = 0 → defect e q = 0) →
        halfLine e ⊆ halfLine d := by
      intro d e hs he hr hr' h
      obtain ⟨c, rfl⟩ := mul_of_ray hr hs he h
      obtain ⟨q, hq, hne⟩ := hr.ne
      have hpos : 0 < defect d q := lt_of_le_of_ne (hr.nonneg q hq) hne.symm
      have h7 := hr'.nonneg q hq
      have h8 : c • d = fun i j => c * d i j + 0 * d i j := by
        funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h8, defect_comb, zero_mul, add_zero] at h7
      have hc := nonneg_of_mul_nonneg_left h7 hpos
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u * c, mul_nonneg hu hc, by rw [smul_smul]⟩
    exact Set.Subset.antisymm (key he hs hr' hr h4) (key hs he hr hr' h3)
  · rintro F - _ ⟨⟨v, hv, rfl⟩, hj⟩ _ ⟨⟨w, hw, rfl⟩, hj'⟩ ⟨d, hs, hr, hF, h1⟩ ⟨e, he, hr', hF', h2⟩
    have h3 : zset base0 (defect d) = zset base0 (defect e) := by
      have h4 : e ∈ halfLine d := by rw [← hF, hF']; exact halfLine_self
      obtain ⟨c, -, rfl⟩ := h4
      have h8 : c • d = fun i j => c * d i j + 0 * d i j := by
        funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
      refine (zset_of_mul hr'.ne (a := c) fun q _ => ?_).symm
      rw [h8, defect_comb]; ring
    have hn := (joined_iff v).1 hj
    refine (hn.third one_ray hv hw ?_ hj'.1).symm
    rw [← hbase, h1, h3, ← h2]
    exact inter_subset_right

end Topo
end NineSites
