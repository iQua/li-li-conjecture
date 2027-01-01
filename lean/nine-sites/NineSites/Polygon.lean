import NineSites.Local

set_option autoImplicit false

/-!
# Faces

`p` is an element of the cone `(E, W)` and `σ` its zero set. The smallest face containing `p` is
the cone `(face E σ, W \ σ)`. Its rays are the rays of `(E, W)` that vanish on `σ`.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

omit [Fintype J] [DecidableEq J] in
/-- Rows on which nothing new happens do not change the dimension. -/
theorem dim_congr {Y : Finset J} (hY : Y ⊆ W)
    (h : ∀ y ∈ E, (∀ j ∈ Y, y j = 0) → ∀ j ∈ W, y j = 0) : dim E Y = dim E W := by
  let f : (W → ℝ) →ₗ[ℝ] (Y → ℝ) := LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, hY j.2⟩
  have hf : (E.map (res W)).map f = E.map (res Y) := by rw [← Submodule.map_comp]; rfl
  let g := f.domRestrict (E.map (res W))
  have hr : LinearMap.range g = E.map (res Y) := by rw [LinearMap.range_domRestrict, hf]
  have hker : LinearMap.ker g = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, y, hy, rfl⟩ hz
    exact Subtype.ext (funext fun j => h y hy (fun j hj => congrFun hz ⟨j, hj⟩) j.val j.2)
  have h1 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hker)
  rw [hr] at h1
  exact h1

omit [Fintype J] in
theorem dim_face (σ : Finset J) : dim (face E σ) (W \ σ) = dim (face E σ) W :=
  dim_congr sdiff_subset fun y hy h j hj => by
    by_cases hσ : j ∈ σ
    · exact hy.2 j hσ
    · exact h j (mem_sdiff.2 ⟨hj, hσ⟩)

omit [Fintype J] in
theorem zset_sdiff {σ : Finset J} (y : J → ℝ) : zset (W \ σ) y = zset W y \ σ := by
  ext j; rw [mem_zset, mem_sdiff, mem_sdiff, mem_zset]; tauto

omit [Fintype J] in
theorem ray_face {σ : Finset J} {y : J → ℝ} (hy : Ray E W y) (h : ∀ j ∈ σ, y j = 0) :
    Ray (face E σ) (W \ σ) y := by
  refine ⟨mem_face.2 ⟨hy.mem, h⟩, fun j hj => hy.nonneg j (mem_sdiff.1 hj).1, ?_,
    fun w hw h0 => ?_⟩
  · obtain ⟨j, hj, hne⟩ := hy.ne
    exact ⟨j, mem_sdiff.2 ⟨hj, fun hσ => hne (h j hσ)⟩, hne⟩
  · obtain ⟨a, ha⟩ := hy.ray w hw.1 fun j hj hz => by
      by_cases hσ : j ∈ σ
      · exact hw.2 j hσ
      · exact h0 j (mem_sdiff.2 ⟨hj, hσ⟩) hz
    exact ⟨a, fun j hj => ha j (mem_sdiff.1 hj).1⟩

omit [Fintype J] in
theorem ray_of_face {σ : Finset J} {y : J → ℝ} (hy : Ray (face E σ) (W \ σ) y)
    (hσ : σ ⊆ zset W y) : Ray E W y := by
  have h0 : ∀ j ∈ σ, y j = 0 := fun j hj => (mem_zset.1 (hσ hj)).2
  refine ⟨hy.mem.1, fun j hj => ?_, ?_, fun w hw h => ?_⟩
  · by_cases hjσ : j ∈ σ
    · exact (h0 j hjσ).ge
    · exact hy.nonneg j (mem_sdiff.2 ⟨hj, hjσ⟩)
  · obtain ⟨j, hj, hne⟩ := hy.ne
    exact ⟨j, (mem_sdiff.1 hj).1, hne⟩
  · have hwσ : ∀ j ∈ σ, w j = 0 := fun j hj => h j (mem_zset.1 (hσ hj)).1 (h0 j hj)
    obtain ⟨a, ha⟩ := hy.ray w (mem_face.2 ⟨hw, hwσ⟩) fun j hj hz => h j (mem_sdiff.1 hj).1 hz
    refine ⟨a, fun j hj => ?_⟩
    by_cases hjσ : j ∈ σ
    · rw [hwσ j hjσ, h0 j hjσ, mul_zero]
    · exact ha j (mem_sdiff.2 ⟨hj, hjσ⟩)

omit [Fintype J] in
theorem zset_face_inj {σ : Finset J} {y w : J → ℝ} (hy : σ ⊆ zset W y) (hw : σ ⊆ zset W w)
    (h : zset (W \ σ) y = zset (W \ σ) w) : zset W y = zset W w := by
  rw [zset_sdiff, zset_sdiff] at h
  rw [← sdiff_union_of_subset hy, h, sdiff_union_of_subset hw]

omit [Fintype J] in
theorem nbr_face {σ : Finset J} {y w : J → ℝ} (hy : Ray E W y) (hw : Ray E W w)
    (hyσ : σ ⊆ zset W y) (hwσ : σ ⊆ zset W w) :
    Nbr (face E σ) (W \ σ) y w ↔ Nbr E W y w := by
  have hy' := ray_face hy fun j hj => (mem_zset.1 (hyσ hj)).2
  have hw' := ray_face hw fun j hj => (mem_zset.1 (hwσ hj)).2
  have hne : zset (W \ σ) w ≠ zset (W \ σ) y ↔ zset W w ≠ zset W y :=
    not_congr ⟨zset_face_inj hwσ hyσ, fun h => by rw [zset_sdiff, zset_sdiff, h]⟩
  unfold Nbr
  rw [hne]
  refine and_congr_right fun h => ?_
  rw [dim_two_iff (mem_face_left hy'.mem) (mem_face_right hw'.mem) hy'.ne
      (hw'.not_mul (hne.2 h)),
    dim_two_iff (mem_face_left hy.mem) (mem_face_right hw.mem) hy.ne (hw.not_mul h)]
  constructor
  · intro H v hv
    have hvσ : ∀ j ∈ σ, v j = 0 := fun j hj => hv.2 j (mem_inter.2 ⟨hyσ hj, hwσ hj⟩)
    obtain ⟨a, b, hab⟩ := H v (mem_face.2 ⟨mem_face.2 ⟨hv.1, hvσ⟩, fun j hj => hv.2 j (by
      rw [zset_sdiff, zset_sdiff] at hj
      exact mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hj).1).1, (mem_sdiff.1 (mem_inter.1 hj).2).1⟩)⟩)
    refine ⟨a, b, fun j hj => ?_⟩
    by_cases hjσ : j ∈ σ
    · rw [hvσ j hjσ, (mem_zset.1 (hyσ hjσ)).2, (mem_zset.1 (hwσ hjσ)).2]; ring
    · exact hab j (mem_sdiff.2 ⟨hj, hjσ⟩)
  · intro H v hv
    obtain ⟨a, b, hab⟩ := H v (mem_face.2 ⟨hv.1.1, fun j hj => by
      by_cases hjσ : j ∈ σ
      · exact hv.1.2 j hjσ
      · refine hv.2 j ?_
        rw [zset_sdiff, zset_sdiff]
        exact mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 hj).1, hjσ⟩,
          mem_sdiff.2 ⟨(mem_inter.1 hj).2, hjσ⟩⟩⟩)
    exact ⟨a, b, fun j hj => hab j (mem_sdiff.1 hj).1⟩

/-- **Walking in a face.** In the face of `p`, a set of rays closed under adjacency outside the
marked set `M` contains all other rays, when the homology condition holds. -/
theorem walk {p : J → ℝ} (hp : p ∈ E) (hp0 : ∀ j ∈ W, 0 ≤ p j)
    (hdim : 2 ≤ dim (face E (zset W p)) W) (K M : Set (Finset J))
    (hM : ∀ Z ∈ M, ∃ h, Ray E W h ∧ zset W p ⊆ zset W h ∧ zset W h = Z)
    (hK : ∀ v w, Ray E W v → Ray E W w → zset W p ⊆ zset W v → zset W p ⊆ zset W w →
      zset W v ∈ K → Nbr E W v w → zset W w ∈ K ∨ zset W w ∈ M)
    (hvan : Vanishes (Gen ((· \ zset W p) '' M)) (dim (face E (zset W p)) W - 2))
    {k : J → ℝ} (hk : Ray E W k) (hkp : zset W p ⊆ zset W k) (hkK : zset W k ∈ K)
    (hkM : zset W k ∉ M) {u : J → ℝ} (hu : Ray E W u) (hup : zset W p ⊆ zset W u) :
    zset W u ∈ K ∨ zset W u ∈ M := by
  set σ := zset W p with hσ
  have hback : ∀ {y : J → ℝ} (N : Set (Finset J)), σ ⊆ zset W y →
      ((zset (W \ σ) y ∈ (· \ σ) '' {Z ∈ N | σ ⊆ Z}) ↔ zset W y ∈ N) := by
    intro y N hy
    constructor
    · rintro ⟨Z, ⟨hZ, hσZ⟩, e⟩
      rw [zset_sdiff] at e
      simp only at e
      rwa [← sdiff_union_of_subset hy, ← e, sdiff_union_of_subset hσZ]
    · exact fun h => ⟨_, ⟨h, hy⟩, (zset_sdiff y).symm⟩
  have hMσ : {Z ∈ M | σ ⊆ Z} = M := by
    ext Z
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨h', _, h2, rfl⟩ := hM Z h
    exact h2
  have h0 : ∀ y : J → ℝ, σ ⊆ zset W y → ∀ j ∈ σ, y j = 0 := fun y hy j hj => (mem_zset.1 (hy hj)).2
  have hzero : ∀ y : J → ℝ, Ray (face E σ) (W \ σ) y → σ ⊆ zset W y := fun y hy j hj =>
    mem_zset.2 ⟨zset_subset _ _ hj, hy.mem.2 j hj⟩
  have key := complete_of_marks (E := face E σ) (W := W \ σ) (x0 := p)
    (mem_face.2 ⟨hp, fun j hj => (mem_zset.1 hj).2⟩)
    (fun j hj => lt_of_le_of_ne (hp0 j (mem_sdiff.1 hj).1) fun h =>
      (mem_sdiff.1 hj).2 (mem_zset.2 ⟨(mem_sdiff.1 hj).1, h.symm⟩))
    (by rw [dim_face]; exact hdim) ((· \ σ) '' {Z ∈ K | σ ⊆ Z}) ((· \ σ) '' M) ?_ ?_
    (by rw [dim_face]; exact hvan) (ray_face hk (h0 k hkp)) ((hback K hkp).2 hkK)
    (by rw [← hMσ]; exact fun h => hkM ((hback M hkp).1 h)) (ray_face hu (h0 u hup))
  · rw [hback K hup] at key
    refine key.imp_right fun h => ?_
    rw [← hMσ] at h
    exact (hback M hup).1 h
  · rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨h, hh, hσh, rfl⟩ := hM Z hZ
    exact ⟨h, ray_face hh (h0 h hσh), zset_sdiff h⟩
  · intro v w hv hw hvK hn
    have hvσ := hzero v hv
    have hwσ := hzero w hw
    have hv' := ray_of_face hv hvσ
    have hw' := ray_of_face hw hwσ
    refine (hK v w hv' hw' hvσ hwσ ((hback K hvσ).1 hvK) ((nbr_face hv' hw' hvσ hwσ).1 hn)).imp
      (fun h => (hback K hwσ).2 h) fun h => ?_
    rw [← hMσ]
    exact (hback M hwσ).2 h

/-- A cone of dimension two has a second ray. -/
theorem exists_second {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j) (hdim : dim E W = 2)
    {w : J → ℝ} (hw : Ray E W w) : ∃ t, Ray E W t ∧ zset W t ≠ zset W w := by
  classical
  obtain ⟨i, hi, hi0⟩ : ∃ i ∈ W, w i = 0 := by
    by_contra hn
    push Not at hn
    have h1 := dim_tangent hw
    have h2 : zset W w = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun j hj => hn j (zset_subset _ _ hj) (mem_zset.1 hj).2
    have h3 : dim E ∅ = 0 := by
      have : Subsingleton (E.map (res ∅)) :=
        ⟨fun a b => Subtype.ext (funext fun j => absurd j.2 (notMem_empty _))⟩
      exact finrank_zero_of_subsingleton
    rw [h2, h3, hdim] at h1
    omega
  obtain ⟨k, hk, hmin⟩ := (W.filter fun j => w j ≠ 0).exists_min_image (fun j => x0 j / w j)
    (by obtain ⟨j, hj, h⟩ := hw.ne; exact ⟨j, mem_filter.2 ⟨hj, h⟩⟩)
  obtain ⟨hkW, hk0⟩ := mem_filter.1 hk
  have hkpos : 0 < w k := lt_of_le_of_ne (hw.nonneg k hkW) hk0.symm
  set m := x0 k / w k with hm
  have hmk : m * w k = x0 k := div_mul_cancel₀ _ hk0
  set t : J → ℝ := fun j => x0 j - m * w j with ht
  have htE : t ∈ E := E.sub_mem hx0 (E.smul_mem m hw.mem)
  have htk : t k = 0 := by simp only [ht, hmk, sub_self]
  have hti : 0 < t i := by simp only [ht, hi0, mul_zero, sub_zero]; exact h0 i hi
  have hnot : ∀ a : ℝ, ¬ ∀ j ∈ W, t j = a * w j := fun a h => by
    have := h i hi; rw [hi0, mul_zero] at this; linarith
  have hpl := (dim_two_iff hw.mem htE hw.ne hnot).1 hdim
  refine ⟨t, ⟨htE, fun j hj => ?_, ⟨i, hi, hti.ne'⟩, fun y hy h => ?_⟩, fun h => ?_⟩
  · by_cases hj0 : w j = 0
    · simp only [ht, hj0, mul_zero, sub_zero]; exact (h0 j hj).le
    · have hjpos : 0 < w j := lt_of_le_of_ne (hw.nonneg j hj) (Ne.symm hj0)
      have h1 := (le_div_iff₀ hjpos).1 (hmin j (mem_filter.2 ⟨hj, hj0⟩))
      simp only [ht]; linarith
  · obtain ⟨a, b, hab⟩ := hpl y hy
    have ha : a = 0 := by
      have := hab k hkW
      rw [h k hkW htk, htk, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hk0
    exact ⟨b, fun j hj => by rw [hab j hj, ha]; ring⟩
  · have h1 : k ∈ zset W w := h ▸ mem_zset.2 ⟨hkW, htk⟩
    exact hk0 (mem_zset.1 h1).2

end NineSites.Cone
