import NineSites.StepTheorem

set_option autoImplicit false

/-! # The step that removes one orbit -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom NineSites.Sep

theorem vanishes_low {vs : Array (Array Int)} (h : Rows vs) {F G : List Mask} {k : ℕ}
    (hF : ∀ m ∈ F, IsFlat vs m) (hG : ∀ m ∈ G, IsFlat vs m ∧ lowRank vs m (k + 1) = true)
    (hv : Vanishes (Cx F) (k + 1)) : Vanishes (Cx (G ++ F)) (k + 1) := by
  have h1 := vanishes_of_rank h.rowV_ne k (F.map Mask.toSet) (fun Z hZ => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
      exact (hF m hm).flat) hv (G.map Mask.toSet) (fun Z hZ => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
      obtain ⟨hm, hr⟩ := hG m hm
      exact ⟨hm.flat, Nat.le_of_lt_succ (lt_of_le_of_lt (rk_rowV hm h.le)
        (lowRank_spec h.size k.succ_pos hr))⟩)
  rw [← List.map_append] at h1
  exact h1

/-- A stable set of rays that is given by lists of points. -/
structure Listed (T : Set (Finset (RowT 9))) (Ls : List (Array (Array Int))) : Prop where
  mem : ∀ Z, Z ∈ T ↔ ∃ L ∈ Ls, ∃ a ∈ L, zset univ (vecOf 9 a) = Z
  ray : ∀ L ∈ Ls, ∀ a ∈ L, Cone.Ray (En 9) univ (vecOf 9 a)
  stable : Stable T

theorem Rel.ray {z a : Array Int} (h : Rel z a) (hz : Cone.Ray (En 9) univ (vecOf 9 z)) :
    Cone.Ray (En 9) univ (vecOf 9 a) := by
  obtain ⟨h1, σ, π, hπ, h2⟩ := h
  have := ray_pull (matOf_mat 9 z) hz σ hπ
  unfold vecOf
  rwa [h1, h2]

theorem listed_nil : Listed ∅ [] :=
  ⟨fun Z => by simp, fun L hL => absurd hL (by simp), fun _ _ _ _ _ _ h => absurd h (by simp)⟩

theorem Listed.cons {T : Set (Finset (RowT 9))} {Ls : List (Array (Array Int))} (h : Listed T Ls)
    {z : Array Int} {L : Array (Array Int)} (hL : isOrbit z L = true)
    (hz : Cone.Ray (En 9) univ (vecOf 9 z)) : Listed (T ∪ Orbit z) (L :: Ls) := by
  refine ⟨fun Z => ⟨?_, ?_⟩, fun L' hL' a ha => ?_, fun σ π hπ t r hr hZ => ?_⟩
  · rintro (h1 | h1)
    · obtain ⟨L', h2, h3⟩ := (h.mem Z).1 h1
      exact ⟨L', List.mem_cons_of_mem _ h2, h3⟩
    · exact ⟨L, List.mem_cons_self, orbit_list hL h1⟩
  · rintro ⟨L', h2, a, ha, rfl⟩
    rcases List.mem_cons.1 h2 with rfl | h2
    · exact Or.inr (isOrbit_rel hL a ha).mem
    · exact Or.inl ((h.mem _).2 ⟨L', h2, a, ha, rfl⟩)
  · rcases List.mem_cons.1 hL' with rfl | h2
    · exact (isOrbit_rel hL a ha).ray hz
    · exact h.ray L' h2 a ha
  · exact hZ.imp (h.stable σ π hπ t r hr) (orbit_inv z σ π hπ t r hr)

theorem Stable.img {T : Set (Finset (RowT 9))} (hT : Stable T) {γ : Equiv.Perm (RowT 9)}
    {σ : Fin 9 → Bool} {π : Fin 9 → Fin 9} (hπ : Function.Bijective π)
    (hγ : ∀ t r, Mat t r → tw γ (slack t r) = slack t (pull σ π r)) {y : RowT 9 → ℝ}
    (hy : y ∈ En 9) : zset univ (tw γ y) ∈ T ↔ zset univ y ∈ T := by
  obtain ⟨t, r, hr, rfl⟩ := mem_En.1 hy
  rw [hγ t r hr]
  refine ⟨fun h => ?_, hT σ π hπ t r hr⟩
  obtain ⟨τ, ρ, hρ, h1⟩ := pull_back hπ σ
  have := hT τ ρ hρ t _ (hr.pull σ π) h
  rwa [h1] at this

section
variable {x : Array Int} {P : Finset (Fin 192)} {ws : Fin 192 → RowT 9}

/-- The complex of the marked points at `x`, on the positions of the tight rows. -/
theorem local_vanishes (h : Tight x (tightOf x) P ws) (hray : Cone.Ray (En 9) univ (vecOf 9 x))
    {H : Set (Finset (RowT 9))} {Ls : List (Array (Array Int))} (hH : Listed H Ls) {F : Array Mask}
    {S : Std.HashSet Mask} (hS : ∀ m, S.contains m = true ↔ ∃ L ∈ Ls, ∃ a ∈ L, tr x a = m)
    (hF : ∀ m ∈ F, S.contains m = true ∧ m ≠ firstMask (tightRows x).length)
    (hcov : ∀ m, S.contains m = true → covered (rowVecs (tightRows x))
      (firstMask (tightRows x).length) F (setOf F.toList) m = true)
    (hp : ∀ i < F.size, partOk x F i = true) :
    Vanishes (Gen {A | ∃ Z ∈ H, Z ≠ zset univ (vecOf 9 x) ∧ posOf P ws Z = A}) 34 := by
  set vs := rowVecs (tightRows x) with hvs
  set all := firstMask (tightRows x).length with hall
  have flat : ∀ m, S.contains m = true → IsFlat vs m := fun m hm => by
    obtain ⟨L, -, a, -, rfl⟩ := (hS m).1 hm; exact h.flat a
  have h1 : Vanishes (Cx F.toList) (33 + 1) :=
    vanishes_parts h.rows F (fun m hm => flat m (hF m hm).1) hp
  let G := S.toList.filter fun m => m != all && lowRank vs m 34
  have hG : ∀ m, m ∈ G ↔ S.contains m = true ∧ m ≠ all ∧ lowRank vs m 34 = true := fun m => by
    simp only [G, List.mem_filter, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains,
      Bool.and_eq_true, bne_iff_ne]
  have h2 := vanishes_low h.rows (F := F.toList) (G := G) (k := 33)
    (fun m hm => flat m (hF m (Array.mem_toList_iff.1 hm)).1)
    (fun m hm => ⟨flat m ((hG m).1 hm).1, ((hG m).1 hm).2.2⟩) h1
  have hT : ∀ a, (tr x a).toSet ⊆ P := fun a => by rw [h.trace]; exact posOf_sub _
  refine Vanishes.congr h2 ?_ ?_
  · rintro τ ⟨_, ⟨Z, hZ, hne, rfl⟩, hs⟩ hc
    obtain ⟨L, hL, a, ha, rfl⟩ := (hH.mem Z).1 hZ
    rw [← h.trace] at hs
    have hSa : S.contains (tr x a) = true := (hS _).2 ⟨L, hL, a, ha, rfl⟩
    have hna : tr x a ≠ all := fun e => hne (hray.eq_of_subset (hH.ray L hL a ha)
      (h.pos_le (by rw [← h.trace a, e, h.all]; exact posOf_sub _) Subset.rfl))
    have hcv := hcov _ hSa
    simp only [covered, Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff] at hcv
    rw [mem_cx]
    rcases hcv with (((hc1 | hc1) | hc1) | hc1) | hc1
    · exact absurd hc1 hna
    · have := card_le_card hs
      rw [← count_eq] at this
      omega
    · exact ⟨_, List.mem_append_right _ ((setOf_contains _ _).1 hc1), hs⟩
    · exact ⟨_, List.mem_append_left _ ((hG _).2 ⟨hSa, hna, hc1⟩), hs⟩
    · obtain ⟨n, hn, hs'⟩ := Array.any_eq_true'.1 hc1
      exact ⟨n, List.mem_append_right _ (Array.mem_toList_iff.2 hn), hs.trans (sub_spec hs')⟩
  · intro τ hτ _
    obtain ⟨m, hm, hs⟩ := mem_cx.1 hτ
    have hm' : S.contains m = true ∧ m ≠ all := by
      rcases List.mem_append.1 hm with hm | hm
      · exact ⟨((hG m).1 hm).1, ((hG m).1 hm).2.1⟩
      · exact hF m (Array.mem_toList_iff.1 hm)
    obtain ⟨L, hL, a, ha, rfl⟩ := (hS m).1 hm'.1
    refine ⟨_, ⟨_, (hH.mem _).2 ⟨L, hL, a, ha, rfl⟩, fun e => hm'.2 (toSet_inj ?_), rfl⟩, ?_⟩
    · rw [h.trace, e, h.all]
      ext p
      rw [mem_posOf]
      exact ⟨And.left, fun hp => ⟨hp, h.image ▸ mem_image_of_mem ws hp⟩⟩
    · rw [← h.trace]; exact hs

end

/-- **One removal.** `B` has been removed, and the orbit of `x` is removed now. -/
theorem remove_orbit {x : Array Int} {Ls : List (Array (Array Int))} {L : Array (Array Int)}
    {F : Array Mask} {wit : Mask → Array Int} (hok : stepOk x Ls L F wit = true)
    (hp : ∀ i < F.size, partOk x F i = true) (hL : isOrbit x L = true)
    {B : Set (Finset (RowT 9))} (hB : Listed B Ls) (hconn : Conn (En 9) univ B) :
    Listed (B ∪ Orbit x) (L :: Ls) ∧ Conn (En 9) univ (B ∪ Orbit x) := by
  unfold stepOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  obtain ⟨P, ws, h, hray⟩ := ray_of_rank h1 h2 h3
  have hH := hB.cons hL hray
  refine ⟨hH, ?_⟩
  set S := (L :: Ls).foldl (fun S L => traces (tightRows x) L S) (∅ : Std.HashSet Mask) with hSdef
  have hS : ∀ m, S.contains m = true ↔ ∃ L' ∈ L :: Ls, ∃ a ∈ L', tr x a = m := fun m => by
    rw [hSdef, all_traces]; simp
  have hF : ∀ m ∈ F, S.contains m = true ∧ m ≠ firstMask (tightRows x).length := fun m hm => by
    have := Array.all_eq_true_iff_forall_mem.1 h4 m hm
    simpa using this
  have hcov : ∀ m, S.contains m = true → covered (rowVecs (tightRows x))
      (firstMask (tightRows x).length) F (setOf F.toList) m = true := fun m hm =>
    List.all_eq_true.1 h5 m (by simpa using hm)
  have hloc := local_vanishes h hray hH hS hF hcov hp
  refine hconn.remove inner_mem (fun q _ => one_pos_slack q) (by rw [dim_nine]; norm_num) (fun Z hZ => ?_) (fun u hu hZ => ?_)
    fun u v hu hv hZu hZv hn => ?_
  · obtain ⟨L', hL', a, ha, e⟩ := (hH.mem Z).1 hZ
    exact ⟨_, hH.ray L' hL' a ha, e⟩
  · obtain ⟨σ, π, hπ, e⟩ := hZ
    obtain ⟨γ, hγ, hγ'⟩ := relabel σ hπ
    have e : zset univ u = img γ (zset univ (vecOf 9 x)) := by
      rw [e, ← hγ' _ _ (matOf_mat 9 x), zset_univ_tw]; rfl
    rw [dim_nine]
    have hinj : Set.InjOn (fun p => γ (ws p)) P := fun p hp q hq hpq => h.inj hp hq (γ.injective hpq)
    have h7 := vanishes_image hinj (fun A hA => by
      obtain ⟨Z, -, -, rfl⟩ := hA; exact posOf_sub _) hloc
    have e' : Lk (B ∪ Orbit x) (zset univ u) = (·.image fun p => γ (ws p)) ''
        {A | ∃ Z ∈ B ∪ Orbit x, Z ≠ zset univ (vecOf 9 x) ∧ posOf P ws Z = A} := by
      have himg : ∀ Z, (posOf P ws Z).image (fun p => γ (ws p)) = zset univ u ∩ img γ Z := by
        intro Z
        rw [e, ← img_inter, ← h.image_pos, img, map_eq_image, image_image]; rfl
      ext A
      constructor
      · rintro ⟨Z, ⟨hZ, hne⟩, rfl⟩
        obtain ⟨L', hL', a, ha, rfl⟩ := (hH.mem Z).1 hZ
        have h8 := (hH.stable.img hπ hγ' (Pres.inv hγ _ (vecOf_mem 9 a))).1
          (by rw [tw_inv]; exact hZ)
        have h9 : img γ (zset univ (tw γ⁻¹ (vecOf 9 a))) = zset univ (vecOf 9 a) := by
          rw [← zset_univ_tw, tw_inv]
        refine ⟨_, ⟨_, h8, fun h10 => hne ?_, rfl⟩, ?_⟩
        · rw [← h9, h10, e]
        · show (posOf P ws _).image _ = _
          rw [himg, h9]
      · rintro ⟨_, ⟨Z, hZ, hne, rfl⟩, rfl⟩
        obtain ⟨L', hL', a, ha, rfl⟩ := (hH.mem Z).1 hZ
        refine ⟨img γ (zset univ (vecOf 9 a)), ⟨?_, fun h10 => hne (img_inj (h10.trans e))⟩,
          (himg _).symm⟩
        rw [← zset_univ_tw]
        exact (hH.stable.img hπ hγ' (vecOf_mem 9 a)).2 hZ
    rw [e']; exact h7
  · obtain ⟨σ, π, hπ, e⟩ := hZu
    obtain ⟨γ, hγ, hγ'⟩ := relabel σ hπ
    have e : zset univ u = zset univ (tw γ (vecOf 9 x)) := by
      rw [e, ← hγ' _ _ (matOf_mat 9 x)]; rfl
    have hvO : zset univ (tw γ⁻¹ v) ∈ Orbit x :=
      ((orbit_inv x).img hπ hγ' (Pres.inv hγ _ hv.mem)).1 (by rw [tw_inv]; exact hZv)
    obtain ⟨a, ha, hav⟩ := orbit_list hL hvO
    have hra := hH.ray L List.mem_cons_self a ha
    have hn' : Nbr (En 9) univ (vecOf 9 x) (vecOf 9 a) := by
      have h7 := Nbr.tw (Pres.inv hγ) (hn.congr e rfl)
      rw [inv_tw] at h7
      exact h7.congr rfl hav.symm
    have hT : (tr x a).toSet ⊆ P := by rw [h.trace]; exact posOf_sub _
    have hd : Cone.dim (face (En 9) ((tr x a).toSet.image ws)) univ = 2 := by
      rw [h.trace, h.image_pos]; exact hn'.2
    have hck := List.all_eq_true.1 h6 (tr x a) (by
      have := (traces_contains x L ∅ (tr x a)).2 (Or.inr ⟨a, ha, rfl⟩)
      simpa using this)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff] at hck
    have hpg : polygon x (tightRows x) (rowVecs (tightRows x)) F S (tr x a) (wit (tr x a)) = true := by
      rcases hck with ((hck | hck) | hck) | hck
      · exfalso
        refine hn'.1 (hray.eq_of_subset hra (h.pos_le ?_ Subset.rfl))
        rw [← h.trace a, hck, h.all]; exact posOf_sub _
      · exfalso
        have := h.dim_count hT
        omega
      · exfalso
        have := h.dim_ge hT (by norm_num) hck
        omega
      · exact hck
    obtain ⟨p, hpE, hp0, hpx, hpa, hpd, hpy⟩ := polygon_spec h hray hpg hra hn'
      fun b hb => hcov _ hb
    have hsub : ∀ {A B : Finset (RowT 9)}, A ⊆ B → img γ A ⊆ img γ B := fun hAB j hj =>
      mem_img.2 (hAB (mem_img.1 hj))
    have hva : zset univ v = img γ (zset univ (vecOf 9 a)) := by
      rw [hav, ← zset_univ_tw, tw_inv]
    refine ⟨tw γ p, hγ p hpE, fun j _ => hp0 _ (mem_univ _), ?_, ?_, ?_, fun y hy hpy' hyH => ?_⟩
    · rw [e, zset_univ_tw, zset_univ_tw]; exact hsub hpx
    · rw [hva, zset_univ_tw]; exact hsub hpa
    · rw [zset_univ_tw, dim_face_tw hγ]; exact hpd
    · have h8 := (hH.stable.img hπ hγ' (Pres.inv hγ _ hy.mem)).1 (by rw [tw_inv]; exact hyH)
      obtain ⟨L', hL', b, hb, hby⟩ := (hH.mem _).1 h8
      have h9 : zset univ y = img γ (zset univ (vecOf 9 b)) := by
        rw [hby, ← zset_univ_tw, tw_inv]
      have h10 : zset univ p ⊆ zset univ (vecOf 9 b) := fun j hj => by
        have := hpy' (zset_univ_tw γ p ▸ mem_img.2 (by simpa using hj) : γ j ∈ zset univ (tw γ p))
        rw [h9, mem_img] at this
        simpa using this
      rcases hpy b ((hS _).2 ⟨L', hL', b, hb, rfl⟩) (hH.ray L' hL' b hb) h10 with h11 | h11
      · left; rw [h9, h11, e, zset_univ_tw]
      · right; rw [h9, h11, hva]

/-- A block of the homology test. -/
theorem parts_spec {x : Array Int} {F : Array Mask} {lo n : ℕ}
    (h : partsOk (rowVecs (tightRows x)) n (F.toList.drop lo) = true) :
    ∀ i, lo ≤ i → i < lo + n → i < F.size → partOk x F i = true := by
  intro i h1 h2 h3
  have := partsOk_spec n _ h (i - lo) (by omega) (by simp; omega)
  rw [List.drop_drop, show lo + (i - lo + 1) = i + 1 by omega] at this
  unfold partOk
  convert this using 3
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show lo + (i - lo) = i by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_toList]

end NineSites.Topo
