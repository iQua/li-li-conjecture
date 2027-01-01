import NineSites.Betti
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false

/-!
# The number of components of a skeleton

`Polytope.card_components` counts the components. A bounded polytope of dimension `p` is given by
finitely many linear inequalities `a j x ≤ b j`, all of which are strict at some point. Its vertices
are its extreme points, and its edges the segments between two vertices that are extreme subsets,
that is, faces. If some of the vertices, but not all, are removed, the number of connected
components of the graph that remains is one more than the dimension of the reduced homology modulo
two, in degree `p - 2`, of the complex of the sets of inequalities that are tight at a removed
vertex. A set with `k` elements is a simplex of dimension `k - 1`, so that degree `p - 2` belongs to
the sets with `p - 1` elements.
-/
namespace NineSites.Polytope
open Finset Module NineSites.Sep NineSites.Cone

variable {J : Type} [Fintype J] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The points that satisfy all the inequalities. -/
def poly (a : J → X →ₗ[ℝ] ℝ) (b : J → ℝ) : Set X := {x | ∀ j, a j x ≤ b j}

open Classical in
/-- The inequalities that are tight at a point. -/
noncomputable def tight (a : J → X →ₗ[ℝ] ℝ) (b : J → ℝ) (x : X) : Finset J :=
  univ.filter fun j => a j x = b j

/-- The skeleton of a convex set, without the vertices in `R`. -/
def skeleton (P R : Set X) : SimpleGraph {v : X // v ∈ P.extremePoints ℝ ∧ v ∉ R} where
  Adj v w := v ≠ w ∧ IsExtreme ℝ P (segment ℝ v.1 w.1)
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The complex of the sets of inequalities that are tight together at a vertex in `R`. -/
def complex (a : J → X →ₗ[ℝ] ℝ) (b : J → ℝ) (R : Set X) : Set (Finset J) :=
  {τ | ∃ v ∈ R, τ ⊆ tight a b v}

variable {a : J → X →ₗ[ℝ] ℝ} {b : J → ℝ}

theorem mem_tight {x : X} {j : J} : j ∈ tight a b x ↔ a j x = b j := by simp [tight]

/-! ### The slacks -/

/-- The cone over the polytope, by the slacks of its inequalities. -/
def slk (a : J → X →ₗ[ℝ] ℝ) (b : J → ℝ) : ℝ × X →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi fun j => b j • LinearMap.fst ℝ ℝ X - (a j).comp (LinearMap.snd ℝ ℝ X)

omit [Fintype J] in
theorem slk_apply (t : ℝ) (x : X) (j : J) : slk a b (t, x) j = b j * t - a j x := by
  simp [slk]

omit [Fintype J] in
/-- No direction leads to infinity. -/
theorem zero_of_rec (hb : Bornology.IsBounded (poly a b)) {x0 : X} (h0 : ∀ j, a j x0 < b j)
    {y : X} (hy : ∀ j, a j y ≤ 0) : y = 0 := by
  by_contra hne
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hne
  have hC0 : 0 ≤ C := (norm_nonneg x0).trans (hC x0 fun j => (h0 j).le)
  set s := (C + ‖x0‖ + 1) / ‖y‖ with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := hC (x0 + s • y) fun j => by
    rw [map_add, map_smul, smul_eq_mul]
    have := mul_nonpos_of_nonneg_of_nonpos hs0 (hy j)
    linarith [h0 j]
  have h2 : ‖s • y‖ = C + ‖x0‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs0, hs, div_mul_cancel₀ _ hn.ne']
  have h3 : ‖s • y‖ ≤ ‖x0 + s • y‖ + ‖x0‖ := by
    have := norm_sub_le (x0 + s • y) x0
    rwa [add_sub_cancel_left] at this
  linarith

section
variable (hb : Bornology.IsBounded (poly a b)) {x0 : X} (h0 : ∀ j, a j x0 < b j)
include hb h0

omit [Fintype J] in
/-- A nonzero point of the cone has a positive first coordinate. -/
theorem pos_of_nonneg {t : ℝ} {x : X} (h : ∀ j, 0 ≤ slk a b (t, x) j)
    (hne : ∃ j, slk a b (t, x) j ≠ 0) : 0 < t := by
  by_contra ht
  rw [not_lt] at ht
  have h1 : x - t • x0 = 0 := zero_of_rec hb h0 fun j => by
    rw [map_sub, map_smul, smul_eq_mul]
    have := h j
    rw [slk_apply] at this
    nlinarith [h0 j]
  obtain ⟨j, hj⟩ := hne
  refine hj (le_antisymm ?_ (h j))
  rw [slk_apply, sub_eq_zero.1 h1, map_smul, smul_eq_mul]
  nlinarith [h0 j]

omit [Fintype J] in
theorem slk_injective [Nonempty J] : Function.Injective (slk a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨t, x⟩ h
  have h1 : ∀ j, b j * t - a j x = 0 := fun j => by rw [← slk_apply, h]; rfl
  have key : ∀ (t : ℝ) (x : X), (∀ j, b j * t - a j x = 0) → 0 ≤ t → x = t • x0 := fun t x h1 ht =>
    (sub_eq_zero.1 (zero_of_rec hb h0 (y := t • x0 - x) fun j => by
      rw [map_sub, map_smul, smul_eq_mul]
      nlinarith [h0 j, h1 j])).symm
  have h2 : x = t • x0 := by
    rcases le_total 0 t with ht | ht
    · exact key t x h1 ht
    · have := key (-t) (-x) (fun j => by rw [map_neg]; linarith [h1 j]) (by linarith)
      rwa [neg_smul, neg_inj] at this
  obtain ⟨j⟩ := ‹Nonempty J›
  have h3 := h1 j
  rw [h2, map_smul, smul_eq_mul] at h3
  have h4 : t = 0 := by
    have : t * (b j - a j x0) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [h0 j])
  rw [h2, h4, zero_smul]; rfl

end

theorem zset_slk (x : X) : zset univ (slk a b (1, x)) = tight a b x := by
  ext j
  rw [mem_zset, mem_tight, slk_apply, mul_one, sub_eq_zero]
  exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩

/-- A small step in a direction along which the tight inequalities stay tight. -/
theorem exists_step {x : X} (hx : x ∈ poly a b) {w : X} (hw : ∀ j ∈ tight a b x, a j w = 0) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • w ∈ poly a b ∧ x - ε • w ∈ poly a b := by
  have h1 : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ε * |a j w| ≤ b j - a j x := by
    intro j
    by_cases h : a j x = b j
    · exact ⟨1, one_pos, by rw [hw j (mem_tight.2 h), abs_zero, mul_zero, h, sub_self]⟩
    · have h2 : 0 < b j - a j x := sub_pos.2 (lt_of_le_of_ne (hx j) h)
      refine ⟨(b j - a j x) / (|a j w| + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (a j w)]
  choose e he hle using h1
  obtain ⟨ε, hε, hmin⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε ≤ e j := by
    rcases isEmpty_or_nonempty J with h | h
    · exact ⟨1, one_pos, fun j => (h.false j).elim⟩
    · obtain ⟨i, -, hi⟩ := (univ : Finset J).exists_min_image e univ_nonempty
      exact ⟨e i, he i, fun j => hi j (mem_univ j)⟩
  have h3 : ∀ j, |ε * a j w| ≤ b j - a j x := fun j => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_right (hmin j) (abs_nonneg _)).trans (hle j)
  refine ⟨ε, hε, fun j => ?_, fun j => ?_⟩
  · rw [map_add, map_smul, smul_eq_mul]; linarith [(abs_le.1 (h3 j)).2]
  · rw [map_sub, map_smul, smul_eq_mul]; linarith [(abs_le.1 (h3 j)).1]

section
variable [Nonempty J] (hb : Bornology.IsBounded (poly a b)) {x0 : X} (h0 : ∀ j, a j x0 < b j)
include hb h0

/-- The vertices are the rays of the cone. -/
theorem ray_iff {x : X} :
    Ray (LinearMap.range (slk a b)) univ (slk a b (1, x)) ↔ x ∈ (poly a b).extremePoints ℝ := by
  have hinj := slk_injective hb h0
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have := h.nonneg j (mem_univ j)
      rw [slk_apply] at this; linarith
    · rintro y hy z hz ⟨α, β, hα, hβ, hαβ, rfl⟩
      obtain ⟨c, hc⟩ := h.ray _ ⟨(1, y), rfl⟩ fun j _ hj => by
        rw [slk_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hj
        rw [slk_apply]
        have h1 : α * (b j - a j y) + β * (b j - a j z) = 0 := by
          linear_combination hj + (b j) * hαβ
        have h2 := mul_nonneg hβ.le (sub_nonneg.2 (hz j))
        have h3 := mul_nonneg hα.le (sub_nonneg.2 (hy j))
        have h4 : α * (b j - a j y) = 0 := by linarith
        linarith [(mul_eq_zero.1 h4).resolve_left hα.ne']
      have h1 : slk a b (1, y) = slk a b (c • (1, α • y + β • z)) := by
        rw [map_smul]; funext j; exact hc j (mem_univ j)
      have h2 := hinj h1
      rw [Prod.ext_iff] at h2
      have h3 : 1 = c := by simpa using h2.1
      have h4 : y = c • (α • y + β • z) := h2.2
      rw [← h3, one_smul] at h4
      exact h4
  · intro hx
    refine ⟨⟨_, rfl⟩, fun j _ => ?_, ?_, ?_⟩
    · rw [slk_apply]; linarith [hx.1 j]
    · by_contra hn
      push Not at hn
      have : ((1 : ℝ), x) = 0 := hinj (by rw [map_zero]; funext j; exact hn j (mem_univ j))
      exact one_ne_zero (congrArg Prod.fst this)
    · rintro _ ⟨⟨t, z⟩, rfl⟩ hz
      have hw : ∀ j ∈ tight a b x, a j (z - t • x) = 0 := fun j hj => by
        have h1 := mem_tight.1 hj
        have h2 := hz j (mem_univ j) (by rw [slk_apply, h1]; ring)
        rw [slk_apply] at h2
        rw [map_sub, map_smul, smul_eq_mul, h1]; linarith
      obtain ⟨ε, hε, h1, h2⟩ := exists_step hx.1 hw
      have h3 := hx.2 h1 h2 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
      have h4 : z - t • x = 0 := by
        have : ε • (z - t • x) = 0 := by rwa [add_eq_left] at h3
        exact (smul_eq_zero.1 this).resolve_left hε.ne'
      refine ⟨t, fun j _ => ?_⟩
      rw [slk_apply, slk_apply, sub_eq_zero.1 h4, map_smul, smul_eq_mul]; ring

/-- Every ray belongs to a vertex. -/
theorem exists_vertex {y : J → ℝ} (hy : Ray (LinearMap.range (slk a b)) univ y) :
    ∃ x ∈ (poly a b).extremePoints ℝ, tight a b x = zset univ y := by
  obtain ⟨⟨t, z⟩, rfl⟩ := hy.mem
  have ht := pos_of_nonneg hb h0 (fun j => hy.nonneg j (mem_univ j))
    (by obtain ⟨j, -, h⟩ := hy.ne; exact ⟨j, h⟩)
  have e : slk a b (1, t⁻¹ • z) = t⁻¹ • slk a b (t, z) := by
    rw [← map_smul]; congr 1
    rw [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have hne : ∃ j ∈ univ, slk a b (1, t⁻¹ • z) j ≠ 0 := by
    obtain ⟨j, hj, h⟩ := hy.ne
    exact ⟨j, hj, by rw [e]; exact mul_ne_zero (inv_ne_zero ht.ne') h⟩
  have hz : zset univ (slk a b (1, t⁻¹ • z)) = zset univ (slk a b (t, z)) :=
    zset_of_mul hne (a := t⁻¹) fun j _ => by rw [e]; rfl
  refine ⟨t⁻¹ • z, (ray_iff hb h0).1 ⟨⟨_, rfl⟩, fun j hj => ?_, hne, fun w hw h => ?_⟩, by
    rw [← zset_slk, hz]⟩
  · rw [e]; exact mul_nonneg (inv_nonneg.2 ht.le) (hy.nonneg j hj)
  · obtain ⟨c, hc⟩ := hy.ray w hw fun j hj h' => h j hj (by rw [e, Pi.smul_apply, h', smul_zero])
    refine ⟨c * t, fun j hj => ?_⟩
    rw [hc j hj, e, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- A vertex is determined by its tight inequalities. -/
theorem vertex_eq {x y : X} (hx : x ∈ (poly a b).extremePoints ℝ)
    (hy : y ∈ (poly a b).extremePoints ℝ) (h : tight a b x ⊆ tight a b y) : y = x := by
  obtain ⟨c, hc⟩ := ((ray_iff hb h0).2 hx).ray _ ((ray_iff hb h0).2 hy).mem fun j hj h' => by
    have h1 : j ∈ tight a b x := by rw [← zset_slk]; exact mem_zset.2 ⟨hj, h'⟩
    rw [slk_apply, mem_tight.1 (h h1)]; ring
  have h1 : slk a b (1, y) = slk a b (c • (1, x)) := by
    rw [map_smul]; funext j; exact hc j (mem_univ j)
  have h2 := slk_injective hb h0 h1
  rw [Prod.ext_iff] at h2
  have h3 : 1 = c := by simpa using h2.1
  have h4 : y = c • x := h2.2
  rwa [← h3, one_smul] at h4

variable [DecidableEq J]

/-- The edges are the segments of the skeleton. -/
theorem edge_iff {x y : X} (hx : x ∈ (poly a b).extremePoints ℝ)
    (hy : y ∈ (poly a b).extremePoints ℝ) (hne : x ≠ y) :
    IsExtreme ℝ (poly a b) (segment ℝ x y) ↔
      dim (face (LinearMap.range (slk a b)) (tight a b x ∩ tight a b y)) univ = 2 := by
  have hinj := slk_injective hb h0
  have rx := (ray_iff hb h0).2 hx
  have ry := (ray_iff hb h0).2 hy
  have hz : zset univ (slk a b (1, y)) ≠ zset univ (slk a b (1, x)) := fun h => by
    rw [zset_slk, zset_slk] at h
    exact hne (vertex_eq hb h0 hx hy h.ge).symm
  constructor
  · intro h
    rw [← zset_slk, ← zset_slk]
    refine (dim_two_iff (mem_face_left rx.mem) (mem_face_right ry.mem) rx.ne
      (ry.not_mul hz)).2 ?_
    rintro w ⟨⟨⟨t, z⟩, rfl⟩, hw⟩
    set m : X := (1/2 : ℝ) • x + (1/2 : ℝ) • y with hm
    have hmP : m ∈ poly a b := h.1 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
    have htm : ∀ j ∈ tight a b m, a j x = b j ∧ a j y = b j := fun j hj => by
      have h1 := mem_tight.1 hj
      rw [hm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      have h2 := hx.1 j
      have h3 := hy.1 j
      constructor <;> linarith
    obtain ⟨ε, hε, h1, h2⟩ := exists_step hmP (w := z - t • m) fun j hj => by
      obtain ⟨h1, h2⟩ := htm j hj
      have h3 := hw j (mem_inter.2 ⟨by rw [zset_slk]; exact mem_tight.2 h1,
        by rw [zset_slk]; exact mem_tight.2 h2⟩)
      rw [slk_apply] at h3
      rw [map_sub, map_smul, smul_eq_mul, mem_tight.1 hj]; linarith
    obtain ⟨α, β, hα, hβ, hαβ, e⟩ := h.2 h1 h2 (z := m)
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
    have e2 : z = t • m + ε⁻¹ • (α • x + β • y - m) := by
      rw [e, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]; abel
    refine ⟨t / 2 + ε⁻¹ * (α - 1/2), t / 2 + ε⁻¹ * (β - 1/2), fun j _ => ?_⟩
    rw [slk_apply, slk_apply, slk_apply, e2, hm]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    linear_combination (-(ε⁻¹ * b j)) * hαβ
  · intro h
    have hn : Nbr (LinearMap.range (slk a b)) univ (slk a b (1, x)) (slk a b (1, y)) :=
      ⟨hz, by rw [zset_slk, zset_slk]; exact h⟩
    have hsub : segment ℝ x y ⊆ poly a b := by
      rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩ j
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hx.1 j) hα
      have h2 := mul_le_mul_of_nonneg_left (hy.1 j) hβ
      have h3 : α * b j + β * b j = b j := by rw [← add_mul, hαβ, one_mul]
      linarith
    refine ⟨hsub, ?_⟩
    rintro u hu w hw _ ⟨α, β, hα, hβ, hαβ, rfl⟩ ⟨γ, δ, hγ, hδ, hγδ, e⟩
    obtain ⟨p, q, hp, hq, hpq⟩ := hn.comb rx ry (w := slk a b (1, u)) ⟨_, rfl⟩
      (fun j _ => by rw [slk_apply]; linarith [hu j]) fun j hj => by
        obtain ⟨h1, h2⟩ := mem_inter.1 hj
        rw [zset_slk] at h1 h2
        have h3 := congrArg (a j) e
        simp only [map_add, map_smul, smul_eq_mul] at h3
        rw [mem_tight.1 h1, mem_tight.1 h2] at h3
        rw [slk_apply]
        have h4 := mul_nonneg hδ.le (sub_nonneg.2 (hw j))
        have h5 := mul_nonneg hγ.le (sub_nonneg.2 (hu j))
        have h6 : γ * (b j - a j u) + δ * (b j - a j w) = 0 := by
          linear_combination (b j) * hγδ - (b j) * hαβ - h3
        have h7 : γ * (b j - a j u) = 0 := by linarith
        linarith [(mul_eq_zero.1 h7).resolve_left hγ.ne']
    have h1 : slk a b (1, u) = slk a b (p • (1, x) + q • (1, y)) := by
      rw [map_add, map_smul, map_smul]; funext j; exact hpq j (mem_univ j)
    have h2 := hinj h1
    rw [Prod.ext_iff] at h2
    exact ⟨p, q, hp, hq, by simpa using h2.1.symm, h2.2.symm⟩

omit [DecidableEq J] in
theorem dim_range [FiniteDimensional ℝ X] :
    dim (LinearMap.range (slk a b)) univ = finrank ℝ X + 1 := by
  have h1 : Function.Injective ((res (univ : Finset J)).comp (slk a b)) := by
    intro x y h
    exact slk_injective hb h0 (funext fun j => congrFun h ⟨j, mem_univ j⟩)
  rw [dim, ← LinearMap.range_comp, LinearMap.finrank_range_of_inj h1, finrank_prod, finrank_self,
    add_comm]

end

/-- **The number of components.** The polytope is `{x | ∀ j, a j x ≤ b j}`, bounded and of full dimension
`p ≥ 1`; the vertices in `R` are removed, and at least one is left. -/
theorem card_components [DecidableEq J] [FiniteDimensional ℝ X] (a : J → X →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hb : Bornology.IsBounded (poly a b)) (h0 : ∃ x0, ∀ j, a j x0 < b j)
    {p : ℕ} (hp : finrank ℝ X = p) (h1 : 1 ≤ p)
    (R : Set X) (hR : R ⊂ (poly a b).extremePoints ℝ) :
    Nat.card (skeleton (poly a b) R).ConnectedComponent =
      1 + betti (complex a b R) (p - 1) := by
  classical
  obtain ⟨x0, h0⟩ := h0
  have hJ : Nonempty J := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : Subsingleton X := ⟨fun x y => by
      rw [zero_of_rec hb h0 (y := x) fun j => (hn.false j).elim,
        zero_of_rec hb h0 (y := y) fun j => (hn.false j).elim]⟩
    rw [finrank_zero_of_subsingleton] at hp
    omega
  set E := LinearMap.range (slk a b) with hE
  let H : Finset (Finset J) := univ.filter fun Z => ∃ v ∈ R, tight a b v = Z
  have hH : ∀ Z, Z ∈ H ↔ ∃ v ∈ R, tight a b v = Z := fun Z => by simp [H]
  have hK : complex a b R = Gen (H : Set (Finset J)) := by
    ext τ
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨_, mem_coe.2 ((hH _).2 ⟨v, hv, rfl⟩), h⟩
    · rintro ⟨Z, hZ, h⟩
      obtain ⟨v, hv, rfl⟩ := (hH Z).1 (mem_coe.1 hZ)
      exact ⟨v, hv, h⟩
  -- a vertex is covered only if it is removed
  have hcov : ∀ v ∈ (poly a b).extremePoints ℝ, tight a b v ∈ complex a b R ↔ v ∈ R := by
    intro v hv
    refine ⟨fun ⟨r, hr, h⟩ => ?_, fun h => ⟨v, h, Subset.rfl⟩⟩
    rw [← vertex_eq hb h0 hv (hR.1 hr) h]; exact hr
  have hex : ∀ Z : Out E univ (complex a b R), ∃ v, (v ∈ (poly a b).extremePoints ℝ ∧ v ∉ R) ∧
      tight a b v = Z.1 := by
    rintro ⟨_, ⟨y, hy, rfl⟩, hyK⟩
    obtain ⟨v, hv, e⟩ := exists_vertex hb h0 hy
    exact ⟨v, ⟨hv, fun h => hyK (e ▸ (hcov v hv).2 h)⟩, e⟩
  let φ : skeleton (poly a b) R ≃g outGraph E univ (complex a b R) :=
    { toFun := fun v => ⟨tight a b v.1, ⟨⟨_, (ray_iff hb h0).2 v.2.1, zset_slk _⟩,
        fun h => v.2.2 ((hcov v.1 v.2.1).1 h)⟩⟩
      invFun := fun Z => ⟨(hex Z).choose, (hex Z).choose_spec.1⟩
      left_inv := fun v => by
        have hs := (hex ⟨tight a b v.1, ⟨⟨_, (ray_iff hb h0).2 v.2.1, zset_slk _⟩,
          fun h => v.2.2 ((hcov v.1 v.2.1).1 h)⟩⟩).choose_spec
        exact Subtype.ext (vertex_eq hb h0 v.2.1 hs.1.1 hs.2.ge)
      right_inv := fun Z => Subtype.ext (hex Z).choose_spec.2
      map_rel_iff' := by
        rintro ⟨v, hv, hvR⟩ ⟨w, hw, hwR⟩
        show (tight a b w ≠ tight a b v ∧ dim (face E (tight a b v ∩ tight a b w)) univ = 2 ∧
          tight a b v ∩ tight a b w ∉ complex a b R) ↔ _ ∧ _
        constructor
        · rintro ⟨h2, h3, -⟩
          have hne : v ≠ w := fun h => h2 (by rw [h])
          exact ⟨fun h => hne (congrArg Subtype.val h), (edge_iff hb h0 hv hw hne).2 h3⟩
        · rintro ⟨h2, h3⟩
          have hne : v ≠ w := fun h => h2 (Subtype.ext h)
          have h4 : tight a b w ≠ tight a b v := fun h => hne (vertex_eq hb h0 hv hw h.ge).symm
          have h5 := (edge_iff hb h0 hv hw hne).1 h3
          refine ⟨h4, h5, ?_⟩
          rintro ⟨r, hr, hs⟩
          have rv := (ray_iff hb h0).2 hv
          have rw' := (ray_iff hb h0).2 hw
          have rr := (ray_iff hb h0).2 (hR.1 hr)
          have hvr : v ≠ r := fun h => hvR (h ▸ hr)
          have hn : Nbr E univ (slk a b (1, v)) (slk a b (1, w)) :=
            ⟨by rw [zset_slk, zset_slk]; exact h4, by rw [zset_slk, zset_slk]; exact h5⟩
          have h6 := hn.third rv rw' rr (by simpa only [zset_slk] using hs) (by
            rw [zset_slk, zset_slk]
            exact fun h => hvr (vertex_eq hb h0 hv (hR.1 hr) h.ge).symm)
          rw [zset_slk, zset_slk] at h6
          exact hwR (vertex_eq hb h0 hw (hR.1 hr) h6.ge ▸ hr) }
  obtain ⟨v, hv, hvR⟩ := Set.exists_of_ssubset hR
  have hne : Nonempty (Out E univ (complex a b R)) := ⟨φ ⟨v, hv, hvR⟩⟩
  rw [Nat.card_congr φ.connectedComponentEquiv]
  rw [hK] at hne ⊢
  refine Cone.card_components (x0 := slk a b (1, x0)) (LinearMap.mem_range_self _ _) (fun j _ => ?_) ?_
    (fun Z hZ => ?_) hne
  · rw [slk_apply]; linarith [h0 j]
  · rw [dim_range hb h0, hp]; omega
  · obtain ⟨r, hr, rfl⟩ := (hH Z).1 hZ
    rw [← zset_slk]
    exact ((ray_iff hb h0).2 (hR.1 hr)).mark

end NineSites.Polytope
