import NineSites.Farkas
import NineSites.Removal

set_option autoImplicit false

/-!
# Rays above a common threshold are linked

`link_form`: two rays at which a linear form is positive, while it is nonpositive on all cuts,
lie in the same component of the graph without the cuts.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

omit [Fintype J] [DecidableEq J] in
theorem ratio_eq (f τ : (J → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → f x = 0)
    (hτ : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → τ x = 0) (hpos : ∀ v, Ray E W v → 0 < τ v)
    {y z : J → ℝ} (hy : Ray E W y) (hz : Ray E W z) (e : zset W y = zset W z) :
    f y / τ y = f z / τ z := by
  obtain ⟨a, ha⟩ := hy.ray z hz.mem fun j hj h => (mem_zset.1 (e ▸ mem_zset.2 ⟨hj, h⟩)).2
  have h1 : ∀ g : (J → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ E, (∀ j ∈ W, x j = 0) → g x = 0) →
      g z = a * g y := fun g hg => by
    have := hg (z - a • y) (E.sub_mem hz.mem (E.smul_mem a hy.mem)) fun j hj => by
      simp [ha j hj]
    rw [map_sub, map_smul, smul_eq_mul] at this
    linarith
  have h2 := hpos z hz
  rw [h1 τ hτ] at h2
  have h3 : a ≠ 0 := by rintro rfl; simp at h2
  rw [h1 f hf, h1 τ hτ, mul_div_mul_left _ _ h3]

omit [DecidableEq J] in
theorem exists_max_ray [DecidableEq J] (f τ : (J → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → f x = 0)
    (hτ : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → τ x = 0) (hpos : ∀ v, Ray E W v → 0 < τ v)
    {v : J → ℝ} (hv : Ray E W v) :
    ∃ w, Ray E W w ∧ ∀ y, Ray E W y → f y * τ w ≤ f w * τ y := by
  classical
  let P : Finset J → Prop := fun Z => ∃ y, Ray E W y ∧ zset W y = Z
  let val : Finset J → ℝ := fun Z => if h : P Z then f h.choose / τ h.choose else 0
  have hval : ∀ {y}, Ray E W y → val (zset W y) = f y / τ y := by
    intro y hy
    have h : P (zset W y) := ⟨y, hy, rfl⟩
    simp only [val, dite_eq_left h]
    exact ratio_eq f τ hf hτ hpos h.choose_spec.1 hy h.choose_spec.2
  obtain ⟨Z, hZ, hmax⟩ := (univ.filter P).exists_max_image val
    ⟨zset W v, mem_filter.2 ⟨mem_univ _, v, hv, rfl⟩⟩
  obtain ⟨w, hw, rfl⟩ := (mem_filter.1 hZ).2
  refine ⟨w, hw, fun y hy => ?_⟩
  have := hmax _ (mem_filter.2 ⟨mem_univ _, y, hy, rfl⟩)
  rw [hval hy, hval hw, div_le_div_iff₀ (hpos y hy) (hpos w hw)] at this
  exact this

omit [Fintype J] in
/-- The other side of a closed set is closed. -/
theorem Closed.compl {B K : Set (Finset J)} (h : Closed E W B K) :
    Closed E W B {Z | Z ∉ K ∧ Z ∉ B} := by
  intro v w hv hw hvK hn
  by_cases hB : zset W w ∈ B
  · exact Or.inr hB
  · exact Or.inl ⟨fun hK => (h w v hw hv hK hn.symm).elim hvK.1 hvK.2, hB⟩

theorem link (f τ : (J → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → f x = 0)
    (hτ : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → τ x = 0) (hpos : ∀ v, Ray E W v → 0 < τ v)
    {B K : Set (Finset J)} (hB : ∀ v, Ray E W v → zset W v ∈ B → f v ≤ 0) (hK : Closed E W B K)
    {v v' : J → ℝ} (hv : Ray E W v) (hv' : Ray E W v') (h0 : 0 < f v) (h0' : 0 < f v')
    (h : zset W v ∈ K) : zset W v' ∈ K := by
  obtain ⟨w, hw, hmax⟩ := exists_max_ray f τ hf hτ hpos hv
  have hwK := threshold f τ hf hτ hpos hB hK hv h h0 hw hmax
  by_contra hn
  have := threshold f τ hf hτ hpos hB hK.compl hv'
    ⟨hn, fun h => absurd (hB v' hv' h) (not_le.2 h0')⟩ h0' hw hmax
  exact this.1 hwK

omit [Fintype J] in
/-- A functional positive at a point of the cone is positive at a ray of its face. -/
theorem exists_ray_pos (f : (J → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → f x = 0)
    {x : J → ℝ} (hx : x ∈ E) (hnn : ∀ j ∈ W, 0 ≤ x j) (h0 : 0 < f x) :
    ∃ v, Ray E W v ∧ zset W x ⊆ zset W v ∧ 0 < f v := by
  by_contra hn
  push Not at hn
  have := nonpos_of_rays (E := face E (zset W x)) (W := W \ zset W x) f (fun y hy h => ?_)
    (fun v hv => ?_) x (mem_face.2 ⟨hx, fun j hj => (mem_zset.1 hj).2⟩)
    fun j hj => hnn j (mem_sdiff.1 hj).1
  · linarith
  · refine hf y hy.1 fun j hj => ?_
    by_cases hz : j ∈ zset W x
    · exact hy.2 j hz
    · exact h j (mem_sdiff.2 ⟨hj, hz⟩)
  · have hs : zset W x ⊆ zset W v := fun j hj => mem_zset.2 ⟨zset_subset _ _ hj, hv.mem.2 j hj⟩
    exact hn v (ray_of_face hv hs) hs

end NineSites.Cone

namespace NineSites.Met
open Finset NineSites.Mom

variable {n : ℕ}

def Cuts (n : ℕ) : Set (Finset (RowT n)) := {Z | ∃ x, Z = Cone.zset univ (slack 1 (cutM x))}

theorem zero_of_rows {y : RowT n → ℝ} (h : ∀ q ∈ univ, y q = 0) : y = 0 :=
  funext fun q => h q (mem_univ q)

theorem slack_mul (c : ℝ) (t : ℝ) (r : Fin n → Fin n → ℝ) :
    slack (c * t) (fun i j => c * r i j) = c • slack t r := slack_smul c t r

/-- Rays with the same zero set are proportional. -/
theorem prop_of_zset (h3 : 3 ≤ n) {t s : ℝ} {r h : Fin n → Fin n → ℝ} (hr : Mat t r) (hh : Mat s h)
    (hR : Cone.Ray (En n) univ (slack t r)) (hs : 0 < s)
    (e : Cone.zset univ (slack t r) = Cone.zset univ (slack s h)) :
    ∃ c : ℝ, 0 < c ∧ t = c * s ∧ ∀ i j, r i j = c * h i j := by
  obtain ⟨a, ha⟩ := hR.ray _ (slack_mem hh) fun q hq h0 =>
    (Cone.mem_zset.1 (e ▸ Cone.mem_zset.2 ⟨hq, h0⟩)).2
  have hm' : Mat (s - a * t) fun i j => h i j - a * r i j :=
    ⟨fun i j => by rw [hh.symm i j, hr.symm i j], fun i => by rw [hh.diag, hr.diag]⟩
  have h0 : slack (s - a * t) (fun i j => h i j - a * r i j) = 0 := by
    funext q
    have := ha q (mem_univ _)
    simp only [slack, rho] at this ⊢
    show _ = (0 : ℝ)
    linear_combination this
  obtain ⟨h1, h2⟩ := slack_inj h3 hm' h0
  have ht := ((ray_iff h3 hr).1 hR).1
  have ha0 : 0 < a := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) ht.le
    linarith
  refine ⟨1 / a, one_div_pos.2 ha0, ?_, fun i j => ?_⟩
  · rw [show s = a * t by linarith, ← mul_assoc, one_div_mul_cancel ha0.ne', one_mul]
  · rw [show h i j = a * r i j by linarith [h2 i j], ← mul_assoc, one_div_mul_cancel ha0.ne',
      one_mul]

/-- A form that is nonpositive on cuts is nonpositive on rays with the zero set of a cut. -/
theorem form_cut (h3 : 3 ≤ n) (φ : ℝ × (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ x, φ (1, cutM x) ≤ 0) {t : ℝ} {r : Fin n → Fin n → ℝ} (hr : Mat t r)
    (hR : Cone.Ray (En n) univ (slack t r)) (h : Cone.zset univ (slack t r) ∈ Cuts n) :
    φ (t, r) ≤ 0 := by
  obtain ⟨x, e⟩ := h
  obtain ⟨c, hc, h1, h2⟩ := prop_of_zset h3 hr (cutM_mat x) hR one_pos e
  have : ((t, r) : ℝ × (Fin n → Fin n → ℝ)) = c • (1, cutM x) :=
    Prod.ext h1 (funext fun i => funext fun j => h2 i j)
  rw [this, map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (hφ x)

/-- **Link by a common violated inequality.** -/
theorem link_form (h3 : 3 ≤ n) (φ : ℝ × (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ x, φ (1, cutM x) ≤ 0) {K : Set (Finset (RowT n))}
    (hK : Cone.Closed (En n) univ (Cuts n) K) {t s : ℝ} {r h : Fin n → Fin n → ℝ} (hr : Mat t r)
    (hh : Mat s h) (hR : Cone.Ray (En n) univ (slack t r)) (hH : Cone.Ray (En n) univ (slack s h))
    (h1 : 0 < φ (t, r)) (h2 : 0 < φ (s, h)) :
    Cone.zset univ (slack t r) ∈ K ↔ Cone.zset univ (slack s h) ∈ K := by
  obtain ⟨g, hg⟩ := exists_back h3
  have hzero : ∀ (f : (RowT n → ℝ) →ₗ[ℝ] ℝ), ∀ x ∈ En n, (∀ j ∈ univ, x j = 0) → f x = 0 :=
    fun f x _ h => by rw [zero_of_rows h, map_zero]
  have hpos : ∀ v, Cone.Ray (En n) univ v → 0 < ((LinearMap.fst ℝ ℝ _).comp g) v := by
    intro v hv
    obtain ⟨t', r', hm, rfl⟩ := mem_En.1 hv.mem
    rw [LinearMap.comp_apply, hg _ _ hm]
    exact ((ray_iff h3 hm).1 hv).1
  have hB : ∀ v, Cone.Ray (En n) univ v → Cone.zset univ v ∈ Cuts n → (φ.comp g) v ≤ 0 := by
    intro v hv hc
    obtain ⟨t', r', hm, rfl⟩ := mem_En.1 hv.mem
    rw [LinearMap.comp_apply, hg _ _ hm]
    exact form_cut h3 φ hφ hm hv hc
  have h1' : 0 < (φ.comp g) (slack t r) := by rwa [LinearMap.comp_apply, hg _ _ hr]
  have h2' : 0 < (φ.comp g) (slack s h) := by rwa [LinearMap.comp_apply, hg _ _ hh]
  exact ⟨Cone.link _ _ (hzero _) (hzero _) hpos hB hK hR hH h1' h2',
    Cone.link _ _ (hzero _) (hzero _) hpos hB hK hH hR h2' h1'⟩

/-- A form positive at a matrix of the cone is positive at a ray with at least its zeros. -/
theorem form_ray (h3 : 3 ≤ n) (φ : ℝ × (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ) {t : ℝ}
    {r : Fin n → Fin n → ℝ} (hr : Mat t r) (hn : Nn t r) (h : 0 < φ (t, r)) :
    ∃ s h, Mat s h ∧ Cone.Ray (En n) univ (slack s h) ∧ 0 < φ (s, h) ∧
      ∀ i j k a b c, rho t r i j k a b c = 0 → rho s h i j k a b c = 0 := by
  obtain ⟨g, hg⟩ := exists_back h3
  obtain ⟨v, hv, hs, hp⟩ := Cone.exists_ray_pos (φ.comp g)
    (fun x _ h => by rw [zero_of_rows h, map_zero]) (slack_mem hr) (fun q _ => hn _ _ _ _ _ _)
    (by rwa [LinearMap.comp_apply, hg _ _ hr])
  obtain ⟨s, h, hm, rfl⟩ := mem_En.1 hv.mem
  rw [LinearMap.comp_apply, hg _ _ hm] at hp
  have hrow : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, rho t r i j k a b c = 0 →
      rho s h i j k a b c = 0 := by
    intro i j k h1 h2 h4 a b c h0
    obtain ⟨q, hq⟩ := exists_row h1 h2 h4 a b c
    rw [← hq s h hm.symm]
    exact (Cone.mem_zset.1 (hs (Cone.mem_zset.2 ⟨mem_univ q, by rw [hq t r hr.symm]; exact h0⟩))).2
  refine ⟨s, h, hm, hv, hp, fun i j k a b c h0 => ?_⟩
  by_cases hdeg : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · exact hrow i j k hdeg.1 hdeg.2.1 hdeg.2.2 a b c h0
  · exact deg_rows h3 hr hn hm hrow hdeg h0

end NineSites.Met
