import NineSites.Polygon

set_option autoImplicit false

/-!
# Linear programming on a slack cone

`nonpos_of_rays`: a functional that is nonpositive on the rays is nonpositive on the cone.
`threshold`: the rays at which a functional is positive form a connected graph. Here it is used
for a functional that is nonpositive on all removed rays.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

omit [Fintype J] in
theorem nonpos_of_rays (g : (J → ℝ) →ₗ[ℝ] ℝ) (hg : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → g x = 0)
    (hr : ∀ v, Ray E W v → g v ≤ 0) :
    ∀ x ∈ E, (∀ j ∈ W, 0 ≤ x j) → g x ≤ 0 := by
  have key : ∀ n : ℕ, ∀ x ∈ E, (∀ j ∈ W, 0 ≤ x j) → (W \ zset W x).card ≤ n → g x ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx _ hc
      refine (hg x hx fun j hj => ?_).le
      by_contra h
      have : j ∈ W \ zset W x := mem_sdiff.2 ⟨hj, fun h' => h (mem_zset.1 h').2⟩
      rw [card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      exact absurd this (notMem_empty _)
    | succ n ih =>
      intro x hx hnn hc
      by_cases h0 : ∀ j ∈ W, x j = 0
      · exact (hg x hx h0).le
      push Not at h0
      by_cases hray : Ray E W x
      · exact hr x hray
      obtain ⟨y, hy, hyz, hyx⟩ : ∃ y ∈ E, (∀ j ∈ W, x j = 0 → y j = 0) ∧
          ∀ a : ℝ, ¬ ∀ j ∈ W, y j = a * x j := by
        by_contra hn
        push Not at hn
        exact hray ⟨hx, hnn, h0, hn⟩
      have hpos : ∀ j ∈ W, x j ≠ 0 → 0 < x j := fun j hj h => lt_of_le_of_ne (hnn j hj) h.symm
      -- first direction: subtract a multiple of `x` from `y`
      obtain ⟨k, hk, hmin⟩ := (W.filter fun j => x j ≠ 0).exists_min_image (fun j => y j / x j)
        (by obtain ⟨j, hj, h⟩ := h0; exact ⟨j, mem_filter.2 ⟨hj, h⟩⟩)
      obtain ⟨hkW, hk0⟩ := mem_filter.1 hk
      set m := y k / x k with hm
      have hmk : m * x k = y k := div_mul_cancel₀ _ hk0
      set z : J → ℝ := y - m • x with hz
      have hzE : z ∈ E := E.sub_mem hy (E.smul_mem m hx)
      have hzv : ∀ j, z j = y j - m * x j := fun j => rfl
      have hznn : ∀ j ∈ W, 0 ≤ z j := by
        intro j hj
        rw [hzv]
        by_cases h : x j = 0
        · rw [hyz j hj h, h]; simp
        · have := (le_div_iff₀ (hpos j hj h)).1 (hmin j (mem_filter.2 ⟨hj, h⟩))
          linarith
      have hzz : ∀ j ∈ W, x j = 0 → z j = 0 := fun j hj h => by rw [hzv, hyz j hj h, h]; ring
      have hzk : z k = 0 := by rw [hzv, hmk, sub_self]
      obtain ⟨i, hi, hi0⟩ : ∃ i ∈ W, z i ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hyx m fun j hj => by have := hn j hj; rw [hzv] at this; linarith
      have smaller : ∀ w : J → ℝ, (∀ j ∈ W, x j = 0 → w j = 0) → (∃ j ∈ W, x j ≠ 0 ∧ w j = 0) →
          (W \ zset W w).card ≤ n := by
        rintro w hw ⟨j, hj, hj0, hwj⟩
        have hss : W \ zset W w ⊂ W \ zset W x := by
          refine (ssubset_iff_of_subset fun l hl => ?_).2 ⟨j, ?_, ?_⟩
          · obtain ⟨hl, hl0⟩ := mem_sdiff.1 hl
            exact mem_sdiff.2 ⟨hl, fun h => hl0 (mem_zset.2 ⟨hl, hw l hl (mem_zset.1 h).2⟩)⟩
          · exact mem_sdiff.2 ⟨hj, fun h => hj0 (mem_zset.1 h).2⟩
          · exact fun h => (mem_sdiff.1 h).2 (mem_zset.2 ⟨hj, hwj⟩)
        have := card_lt_card hss
        omega
      -- second direction: subtract a multiple of `z` from `x`
      obtain ⟨l, hl, hmin'⟩ := (W.filter fun j => z j ≠ 0).exists_min_image (fun j => x j / z j)
        ⟨i, mem_filter.2 ⟨hi, hi0⟩⟩
      obtain ⟨hlW, hl0⟩ := mem_filter.1 hl
      set m' := x l / z l with hm'
      have hml : m' * z l = x l := div_mul_cancel₀ _ hl0
      have hm0 : 0 ≤ m' := div_nonneg (hnn l hlW) (hznn l hlW)
      set w : J → ℝ := x - m' • z with hw
      have hwv : ∀ j, w j = x j - m' * z j := fun j => rfl
      have hwE : w ∈ E := E.sub_mem hx (E.smul_mem m' hzE)
      have hwnn : ∀ j ∈ W, 0 ≤ w j := by
        intro j hj
        rw [hwv]
        by_cases h : z j = 0
        · rw [h, mul_zero, sub_zero]; exact hnn j hj
        · have := (le_div_iff₀ (lt_of_le_of_ne (hznn j hj) (Ne.symm h))).1
            (hmin' j (mem_filter.2 ⟨hj, h⟩))
          linarith
      have h1 := ih z hzE hznn (smaller z hzz ⟨k, hkW, hk0, hzk⟩)
      have h2 := ih w hwE hwnn (smaller w (fun j hj h => by rw [hwv, h, hzz j hj h]; ring)
        ⟨l, hlW, fun h => hl0 (hzz l hlW h), by rw [hwv, hml, sub_self]⟩)
      have h3 : g x = g w + m' * g z := by
        rw [hw, map_sub, map_smul, smul_eq_mul]; ring
      rw [h3]
      have := mul_nonpos_of_nonneg_of_nonpos hm0 h1
      linarith
  exact fun x hx hnn => key _ x hx hnn le_rfl

/-- **Above a threshold.** `f` is nonpositive on the rays in `B`, and `K` is closed under
adjacency outside `B`. If `K` contains a ray with `f > 0`, it contains every maximizer of
`f / τ`. -/
theorem threshold (f τ : (J → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → f x = 0)
    (hτ : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → τ x = 0)
    (hpos : ∀ v, Ray E W v → 0 < τ v) {B K : Set (Finset J)}
    (hB : ∀ v, Ray E W v → zset W v ∈ B → f v ≤ 0)
    (hK : ∀ v w, Ray E W v → Ray E W w → zset W v ∈ K → Nbr E W v w →
      zset W w ∈ K ∨ zset W w ∈ B)
    {v : J → ℝ} (hv : Ray E W v) (hvK : zset W v ∈ K) (hv0 : 0 < f v)
    {w : J → ℝ} (hw : Ray E W w) (hmax : ∀ y, Ray E W y → f y * τ w ≤ f w * τ y) :
    zset W w ∈ K := by
  classical
  -- the ratio depends only on the zero set
  have ratio : ∀ {y z : J → ℝ}, Ray E W y → Ray E W z → zset W y = zset W z →
      f y / τ y = f z / τ z := by
    intro y z hy hz e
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
  -- a visited ray with the largest ratio
  let P : Finset J → Prop := fun Z => ∃ y, Ray E W y ∧ zset W y = Z ∧ Z ∈ K
  let val : Finset J → ℝ := fun Z => if h : P Z then f h.choose / τ h.choose else 0
  have hval : ∀ {y}, Ray E W y → zset W y ∈ K → val (zset W y) = f y / τ y := by
    intro y hy hyK
    have h : P (zset W y) := ⟨y, hy, rfl, hyK⟩
    simp only [val, dite_eq_left h]
    exact ratio h.choose_spec.1 hy h.choose_spec.2.1
  obtain ⟨Z, hZ, hZmax⟩ := (univ.filter P).exists_max_image val
    ⟨zset W v, mem_filter.2 ⟨mem_univ _, v, hv, rfl, hvK⟩⟩
  obtain ⟨y, hy, rfl, hyK⟩ := (mem_filter.1 hZ).2
  have hbest : ∀ z, Ray E W z → zset W z ∈ K → f z / τ z ≤ f y / τ y := fun z hz hzK => by
    rw [← hval hz hzK, ← hval hy hyK]
    exact hZmax _ (mem_filter.2 ⟨mem_univ _, z, hz, rfl, hzK⟩)
  set l := f y / τ y with hl
  have hly : l * τ y = f y := div_mul_cancel₀ _ (hpos y hy).ne'
  have hl0 : 0 < l := (div_pos hv0 (hpos v hv)).trans_le (hbest v hv hvK)
  let g : (J → ℝ) →ₗ[ℝ] ℝ := f - l • τ
  have hgv : ∀ x, g x = f x - l * τ x := fun x => rfl
  have hg : ∀ x ∈ E, (∀ j ∈ W, x j = 0) → g x = 0 := fun x hx h => by
    rw [hgv, hf x hx h, hτ x hx h]; ring
  have hgy : g y = 0 := by rw [hgv, hly, sub_self]
  have hgK : ∀ z, Ray E W z → zset W z ∈ K → g z ≤ 0 := fun z hz hzK => by
    have := (div_le_iff₀ (hpos z hz)).1 (hbest z hz hzK)
    rw [hgv]; linarith
  -- it is a global maximum
  have hglob : ∀ x ∈ E, (∀ j ∈ zset W y, 0 ≤ x j) → g x ≤ 0 := by
    refine nonpos_of_rays g (fun x hx h => ?_) fun t ht => ?_
    · obtain ⟨a, ha⟩ := hy.ray x hx fun j hj h' => h j (mem_zset.2 ⟨hj, h'⟩)
      have := hg (x - a • y) (E.sub_mem hx (E.smul_mem a hy.mem)) fun j hj => by simp [ha j hj]
      rw [map_sub, map_smul, hgy, smul_zero, sub_zero] at this
      exact this
    · obtain ⟨m, hz, hn, -⟩ := hy.pivot ht
      have e : g (fun j => t j - m * y j) = g t := by
        have : (fun j => t j - m * y j) = t - m • y := rfl
        rw [this, map_sub, map_smul, hgy, smul_zero, sub_zero]
      rw [← e]
      rcases hK y _ hy hz hyK hn with h | h
      · exact hgK _ hz h
      · have h1 := hB _ hz h
        have h2 := mul_pos hl0 (hpos _ hz)
        rw [hgv]; linarith
  have hgw : g w = 0 := by
    refine le_antisymm (hglob w hw.mem fun j hj => hw.nonneg j (zset_subset _ _ hj)) ?_
    have h1 := hmax y hy
    rw [← hly] at h1
    have h2 : l * τ w ≤ f w := by
      by_contra h
      have := mul_lt_mul_of_pos_right (not_le.1 h) (hpos y hy)
      linarith
    rw [hgv]; linarith
  by_cases hne : zset W w = zset W y
  · rw [hne]; exact hyK
  -- walk in the face of maximizers
  set p : J → ℝ := y + w with hp
  have hpE : p ∈ E := E.add_mem hy.mem hw.mem
  have hp0 : ∀ j ∈ W, 0 ≤ p j := fun j hj => add_nonneg (hy.nonneg j hj) (hw.nonneg j hj)
  have hpz : zset W p = zset W y ∩ zset W w := by
    ext j
    simp only [mem_inter, mem_zset]
    constructor
    · rintro ⟨hj, h⟩
      have h1 := hy.nonneg j hj; have h2 := hw.nonneg j hj
      have h4 : y j + w j = 0 := h
      exact ⟨⟨hj, by linarith⟩, hj, by linarith⟩
    · rintro ⟨⟨hj, h1⟩, _, h2⟩
      exact ⟨hj, by simp only [hp, Pi.add_apply, h1, h2, add_zero]⟩
  have hgp : g p = 0 := by rw [hp, map_add, hgy, hgw, add_zero]
  have hface : ∀ z, Ray E W z → zset W p ⊆ zset W z → g z = 0 := by
    intro z hz hs
    refine le_antisymm (hglob z hz.mem fun j hj => hz.nonneg j (zset_subset _ _ hj)) ?_
    -- a small multiple of `z` can be subtracted from `p`
    obtain ⟨k, hk, hmin⟩ := (W.filter fun j => z j ≠ 0).exists_min_image (fun j => p j / z j)
      (by obtain ⟨j, hj, h⟩ := hz.ne; exact ⟨j, mem_filter.2 ⟨hj, h⟩⟩)
    obtain ⟨hkW, hk0⟩ := mem_filter.1 hk
    have hzk : 0 < z k := lt_of_le_of_ne (hz.nonneg k hkW) (Ne.symm hk0)
    have hpk : 0 < p k := lt_of_le_of_ne (hp0 k hkW) fun h =>
      hk0 (mem_zset.1 (hs (mem_zset.2 ⟨hkW, h.symm⟩))).2
    set m := p k / z k with hm
    have hm0 : 0 < m := div_pos hpk hzk
    have h1 := hglob (p - m • z) (E.sub_mem hpE (E.smul_mem m hz.mem)) fun j hj => by
      have hjW := zset_subset _ _ hj
      show 0 ≤ p j - m * z j
      by_cases h : z j = 0
      · rw [h, mul_zero, sub_zero]; exact hp0 j hjW
      · have := (le_div_iff₀ (lt_of_le_of_ne (hz.nonneg j hjW) (Ne.symm h))).1
          (hmin j (mem_filter.2 ⟨hjW, h⟩))
        linarith
    rw [map_sub, map_smul, hgp, smul_eq_mul, zero_sub, neg_nonpos] at h1
    exact nonneg_of_mul_nonneg_right h1 hm0
  have hdim : 2 ≤ dim (face E (zset W p)) W := by
    rw [hpz]
    let F := face E (zset W y ∩ zset W w)
    have hli := pair_independent (W := W) hy.ne (hw.not_mul hne)
    have h2 := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h2
    refine h2.symm.le.trans (Submodule.finrank_mono ?_)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.mem_map_of_mem (mem_face_left hy.mem)
    · exact Submodule.mem_map_of_mem (mem_face_right hw.mem)
  have := walk hpE hp0 hdim K ∅ (fun _ h => h.elim) (fun a b ha hb _ hbp haK hab => ?_) ?_ hy
    (by rw [hpz]; exact inter_subset_left) hyK (Set.notMem_empty _) hw
    (by rw [hpz]; exact inter_subset_right)
  · exact this.resolve_right (Set.notMem_empty _)
  · refine Or.inl ((hK a b ha hb haK hab).resolve_right fun h => ?_)
    have h1 := hB b hb h
    have h2 := hface b hb hbp
    have h3 := mul_pos hl0 (hpos b hb)
    rw [hgv] at h2; linarith
  · intro z hz _
    refine ⟨0, fun τ h => absurd rfl h, ?_⟩
    have : z = 0 := by
      funext τ
      by_contra h
      obtain ⟨_, Z, hZ, _⟩ := hz τ h
      rw [Set.image_empty] at hZ
      exact hZ.elim
    rw [this]
    funext τ
    simp [bd]

end NineSites.Cone
