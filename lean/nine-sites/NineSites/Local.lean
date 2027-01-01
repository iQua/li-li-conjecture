import NineSites.Slack

set_option autoImplicit false

/-!
# Neighbors, tangent cones and polygons

Let `x` be a ray of `(E, W)` with zero set `Z`. Its neighbors correspond to the rays of the
tangent cone `(E, Z)`: `Ray.tangent` goes one way and `Ray.pivot` the other.
`complete_of_pivots` is the statement behind the traversal of a cone.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

/-- Two rays spanning a face of dimension two. -/
def Nbr (E : Submodule ℝ (J → ℝ)) (W : Finset J) (x y : J → ℝ) : Prop :=
  zset W y ≠ zset W x ∧ dim (face E (zset W x ∩ zset W y)) W = 2

omit [Fintype J] in
theorem mem_face_left {x y : J → ℝ} (hx : x ∈ E) : x ∈ face E (zset W x ∩ zset W y) :=
  mem_face.2 ⟨hx, fun _ hj => (mem_zset.1 (mem_inter.1 hj).1).2⟩

omit [Fintype J] in
theorem mem_face_right {x y : J → ℝ} (hy : y ∈ E) : y ∈ face E (zset W x ∩ zset W y) :=
  mem_face.2 ⟨hy, fun _ hj => (mem_zset.1 (mem_inter.1 hj).2).2⟩

omit [Fintype J] in
theorem Ray.not_mul {x y : J → ℝ} (hy : Ray E W y) (h : zset W y ≠ zset W x) (a : ℝ) :
    ¬ ∀ j ∈ W, y j = a * x j := fun ha => h (zset_of_mul hy.ne ha)

omit [Fintype J] in
theorem Nbr.symm {x y : J → ℝ} (h : Nbr E W x y) : Nbr E W y x :=
  ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩

omit [Fintype J] in
theorem Nbr.plane {x y : J → ℝ} (hx : Ray E W x) (hy : Ray E W y) (h : Nbr E W x y) :
    ∀ w ∈ E, (∀ j ∈ zset W x ∩ zset W y, w j = 0) → ∃ a b : ℝ, ∀ j ∈ W, w j = a * x j + b * y j :=
  fun w hw h0 => (dim_two_iff (mem_face_left hx.mem) (mem_face_right hy.mem) hx.ne
    (hy.not_mul h.1)).1 h.2 w (mem_face.2 ⟨hw, h0⟩)

omit [Fintype J] [DecidableEq J] in
theorem zset_trace {Z : Finset J} (h : Z ⊆ W) (y : J → ℝ) [DecidableEq J] :
    zset Z y = Z ∩ zset W y := by
  ext j
  rw [mem_inter, mem_zset, mem_zset]
  exact ⟨fun ⟨a, b⟩ => ⟨a, h a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩

omit [Fintype J] in
/-- A neighbor is a ray of the tangent cone. -/
theorem Ray.tangent {x y : J → ℝ} (hx : Ray E W x) (hy : Ray E W y) (h : Nbr E W x y) :
    Ray E (zset W x) y := by
  refine ⟨hy.mem, fun j hj => hy.nonneg j (zset_subset _ _ hj), ?_, fun w hw h0 => ?_⟩
  · by_contra hn
    push Not at hn
    exact h.1 (hx.eq_of_subset hy fun j hj => mem_zset.2 ⟨zset_subset _ _ hj, hn j hj⟩)
  · obtain ⟨a, b, hab⟩ := h.plane hx hy w hw fun j hj =>
      h0 j (mem_inter.1 hj).1 (mem_zset.1 (mem_inter.1 hj).2).2
    exact ⟨b, fun j hj => by rw [hab j (zset_subset _ _ hj), (mem_zset.1 hj).2]; ring⟩

omit [Fintype J] in
/-- A ray of the tangent cone leads to a neighbor. -/
theorem Ray.pivot {x t : J → ℝ} (hx : Ray E W x) (ht : Ray E (zset W x) t) :
    ∃ m : ℝ, Ray E W (fun j => t j - m * x j) ∧ Nbr E W x (fun j => t j - m * x j) ∧
      zset W x ∩ zset W (fun j => t j - m * x j) = zset (zset W x) t := by
  classical
  have hpos : ∀ j ∈ W, j ∉ zset W x → 0 < x j := fun j hj hn =>
    lt_of_le_of_ne (hx.nonneg j hj) fun h => hn (mem_zset.2 ⟨hj, h.symm⟩)
  obtain ⟨k, hk, hmin⟩ := (W \ zset W x).exists_min_image (fun j => t j / x j) (by
    obtain ⟨j, hj, hne⟩ := hx.ne
    exact ⟨j, mem_sdiff.2 ⟨hj, fun h => hne (mem_zset.1 h).2⟩⟩)
  obtain ⟨hkW, hkZ⟩ := mem_sdiff.1 hk
  set m := t k / x k with hm
  have hmk : m * x k = t k := div_mul_cancel₀ _ (hpos k hkW hkZ).ne'
  set y : J → ℝ := fun j => t j - m * x j with hy
  have hyE : y ∈ E := E.sub_mem ht.mem (E.smul_mem m hx.mem)
  have hyZ : ∀ j ∈ zset W x, y j = t j := fun j hj => by
    simp only [hy, (mem_zset.1 hj).2, mul_zero, sub_zero]
  have hyk : y k = 0 := by simp only [hy, hmk, sub_self]
  have hnn : ∀ j ∈ W, 0 ≤ y j := by
    intro j hj
    by_cases hZ : j ∈ zset W x
    · rw [hyZ j hZ]; exact ht.nonneg j hZ
    · have h1 := (le_div_iff₀ (hpos j hj hZ)).1 (hmin j (mem_sdiff.2 ⟨hj, hZ⟩))
      simp only [hy]; linarith
  have htr : zset W x ∩ zset W y = zset (zset W x) t := by
    ext j
    rw [mem_inter, mem_zset (W := zset W x)]
    refine and_congr_right fun hj => ?_
    rw [mem_zset, hyZ j hj]
    exact ⟨And.right, fun h => ⟨zset_subset _ _ hj, h⟩⟩
  have hne : ∃ j ∈ W, y j ≠ 0 := by
    obtain ⟨j, hj, h⟩ := ht.ne
    exact ⟨j, zset_subset _ _ hj, by rwa [hyZ j hj]⟩
  -- everything vanishing on the common rows is a combination of `x` and `y`
  have hplane : ∀ w ∈ E, (∀ j ∈ zset (zset W x) t, w j = 0) →
      ∃ a b : ℝ, ∀ j ∈ W, w j = b * x j + a * y j := by
    intro w hw h0
    obtain ⟨a, ha⟩ := ht.ray w hw fun j hj h => h0 j (mem_zset.2 ⟨hj, h⟩)
    obtain ⟨b, hb⟩ := hx.ray (w - a • y) (E.sub_mem hw (E.smul_mem a hyE)) fun j hj h => by
      have hjZ : j ∈ zset W x := mem_zset.2 ⟨hj, h⟩
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [ha j hjZ, hyZ j hjZ, sub_self]
    refine ⟨a, b, fun j hj => ?_⟩
    have := hb j hj
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hray : Ray E W y := by
    refine ⟨hyE, hnn, hne, fun w hw h0 => ?_⟩
    obtain ⟨a, b, hab⟩ := hplane w hw fun j hj => by
      obtain ⟨h1, h2⟩ := mem_zset.1 hj
      exact h0 j (zset_subset _ _ h1) (by rw [hyZ j h1, h2])
    have hb : b = 0 := by
      have := hab k hkW
      rw [h0 k hkW hyk, hyk, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hpos k hkW hkZ).ne'
    exact ⟨a, fun j hj => by rw [hab j hj, hb]; ring⟩
  have hzne : zset W y ≠ zset W x := fun h => hkZ (h ▸ mem_zset.2 ⟨hkW, hyk⟩)
  refine ⟨m, hray, ⟨hzne, ?_⟩, htr⟩
  refine (dim_two_iff (mem_face_left hx.mem) (mem_face_right hyE) hx.ne
    (hray.not_mul hzne)).2 fun w hw => ?_
  obtain ⟨a, b, hab⟩ := hplane w hw.1 fun j hj => hw.2 j (by rw [htr]; exact hj)
  exact ⟨b, a, hab⟩

omit [Fintype J] in
/-- A ray in the plane of two neighbors is one of them. -/
theorem Nbr.third {x y w : J → ℝ} (hx : Ray E W x) (hy : Ray E W y) (h : Nbr E W x y)
    (hw : Ray E W w) (h0 : zset W x ∩ zset W y ⊆ zset W w) (hwx : zset W w ≠ zset W x) :
    zset W w = zset W y := by
  obtain ⟨a, b, hab⟩ := h.plane hx hy w hw.mem fun j hj => (mem_zset.1 (h0 hj)).2
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ zset W x, y j ≠ 0 := by
    by_contra hn; push Not at hn
    exact h.1 (hx.eq_of_subset hy fun j hj => mem_zset.2 ⟨zset_subset _ _ hj, hn j hj⟩)
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ zset W y, x i ≠ 0 := by
    by_contra hn; push Not at hn
    exact h.1 (hy.eq_of_subset hx fun j hj => mem_zset.2 ⟨zset_subset _ _ hj, hn j hj⟩).symm
  have hjW := zset_subset _ _ hj
  have hiW := zset_subset _ _ hi
  have hb : 0 ≤ b := by
    have h1 := hw.nonneg j hjW
    rw [hab j hjW, (mem_zset.1 hj).2, mul_zero, zero_add] at h1
    by_contra hlt
    linarith [mul_neg_of_neg_of_pos (not_le.1 hlt) (lt_of_le_of_ne (hy.nonneg j hjW) hj'.symm)]
  have ha : 0 ≤ a := by
    have h1 := hw.nonneg i hiW
    rw [hab i hiW, (mem_zset.1 hi).2, mul_zero, add_zero] at h1
    by_contra hlt
    linarith [mul_neg_of_neg_of_pos (not_le.1 hlt) (lt_of_le_of_ne (hx.nonneg i hiW) hi'.symm)]
  rcases ha.eq_or_lt with h1 | h1
  · exact zset_of_mul hw.ne (a := b) fun j hj => by rw [hab j hj, ← h1]; ring
  · refine absurd (hw.eq_of_subset hx fun j hj => ?_).symm hwx
    obtain ⟨hjW, h2⟩ := mem_zset.1 hj
    rw [hab j hjW] at h2
    have h3 := mul_nonneg ha (hx.nonneg j hjW)
    have h4 := mul_nonneg hb (hy.nonneg j hjW)
    exact mem_zset.2 ⟨hjW, (mul_eq_zero.1 (by linarith : a * x j = 0)).resolve_left h1.ne'⟩

/-- The separation theorem for marked rays. -/
theorem complete_of_marks {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j)
    (hdim : 2 ≤ dim E W) (K H : Set (Finset J)) (hH : ∀ Z ∈ H, ∃ h, Ray E W h ∧ zset W h = Z)
    (hK : ∀ v w, Ray E W v → Ray E W w → zset W v ∈ K → Nbr E W v w →
      zset W w ∈ K ∨ zset W w ∈ H)
    (hvan : Vanishes (Gen H) (dim E W - 2)) {k : J → ℝ} (hk : Ray E W k)
    (hkK : zset W k ∈ K) (hkH : zset W k ∉ H) {u : J → ℝ} (hu : Ray E W u) :
    zset W u ∈ K ∨ zset W u ∈ H :=
  sep hx0 h0 hdim K H
    (fun Z hZ => let ⟨h, hh, e⟩ := hH Z hZ; ⟨h, hh.mem, hh.nonneg, hh.ne, e⟩)
    (fun v w hv hw h hne hd => (hK v w hv hw h ⟨hne, hd⟩).imp_right fun h =>
      ⟨_, h, inter_subset_right⟩) hvan hk hkK hkH hu

/-- **Traversal.** `K` is a set of visited rays. For each of them every ray `t` of the tangent
cone leads to a neighbor in `K` or in the marked set `H`. If the marked zero sets generate a
complex without homology in degree `dim - 3`, every ray is visited or marked. -/
theorem complete_of_pivots {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j)
    (hdim : 2 ≤ dim E W) (K H : Set (Finset J)) (hH : ∀ Z ∈ H, ∃ h, Ray E W h ∧ zset W h = Z)
    (hpiv : ∀ v, Ray E W v → zset W v ∈ K → ∀ t, Ray E (zset W v) t →
      ∃ y, Ray E W y ∧ zset W y ≠ zset W v ∧ zset W v ∩ zset W y = zset (zset W v) t ∧
        (zset W y ∈ K ∨ zset W y ∈ H))
    (hvan : Vanishes (Gen H) (dim E W - 2)) {k : J → ℝ} (hk : Ray E W k)
    (hkK : zset W k ∈ K) (hkH : zset W k ∉ H) {u : J → ℝ} (hu : Ray E W u) :
    zset W u ∈ K ∨ zset W u ∈ H := by
  refine sep hx0 h0 hdim K H (fun Z hZ => ?_) (fun v w hv hw hK hne hd => ?_) hvan hk hkK hkH hu
  · obtain ⟨h, hh, e⟩ := hH Z hZ
    exact ⟨h, hh.mem, hh.nonneg, hh.ne, e⟩
  · have hn : Nbr E W v w := ⟨hne, hd⟩
    obtain ⟨y, hy, hyv, htr, hmem⟩ := hpiv v hv hK w (hv.tangent hw hn)
    rw [zset_trace (zset_subset W v)] at htr
    have e := hn.third hv hw hy (by rw [← htr]; exact inter_subset_right) hyv
    rw [e] at hmem
    exact hmem.imp_right fun h => ⟨_, h, inter_subset_right⟩

/-! ### Dimensions -/

/-- The tangent cone at a ray has one dimension less. -/
theorem dim_tangent {x : J → ℝ} (hx : Ray E W x) : dim E (zset W x) + 1 = dim E W := by
  -- restriction from the values on `W` to the values on the zero set
  let f : (W → ℝ) →ₗ[ℝ] (zset W x → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, zset_subset W x j.2⟩
  have hf : (E.map (res W)).map f = E.map (res (zset W x)) := by
    rw [← Submodule.map_comp]; rfl
  let g := f.domRestrict (E.map (res W))
  have hr : LinearMap.range g = E.map (res (zset W x)) := by
    rw [LinearMap.range_domRestrict, hf]
  have hxm : res W x ∈ E.map (res W) := Submodule.mem_map_of_mem hx.mem
  have hker : LinearMap.ker g = Submodule.span ℝ {⟨res W x, hxm⟩} := by
    apply le_antisymm
    · rintro ⟨_, y, hy, rfl⟩ hz
      rw [LinearMap.mem_ker] at hz
      obtain ⟨a, ha⟩ := hx.ray y hy fun j hj h => congrFun hz ⟨j, mem_zset.2 ⟨hj, h⟩⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨a, Subtype.ext (funext fun j => (ha j.val j.2).symm)⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact funext fun j => (mem_zset.1 j.2).2
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, hker, finrank_span_singleton (fun h => by
    obtain ⟨j, hj, hne⟩ := hx.ne
    exact hne (congrFun (congrArg Subtype.val h) ⟨j, hj⟩))] at h1
  exact h1

end NineSites.Cone
