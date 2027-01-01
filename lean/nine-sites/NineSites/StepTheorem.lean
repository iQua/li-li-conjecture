import NineSites.StepSound

set_option autoImplicit false

/-! # Removing one orbit from the graph -/
namespace NineSites.Cone
open Finset Module

section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem dim_mono {E F : Submodule ℝ (J → ℝ)} (h : E ≤ F) (W : Finset J) : dim E W ≤ dim F W :=
  Submodule.finrank_mono (Submodule.map_mono h)

theorem two_le_dim {E : Submodule ℝ (J → ℝ)} {W : Finset J} {x y : J → ℝ} (hx : x ∈ E)
    (hy : y ∈ E) (hx0 : ∃ j ∈ W, x j ≠ 0) (hxy : ∀ a : ℝ, ¬ ∀ j ∈ W, y j = a * x j) :
    2 ≤ dim E W := by
  have hs : Submodule.span ℝ (Set.range ![res W x, res W y]) ≤ E.map (res W) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [Submodule.mem_map_of_mem hx, Submodule.mem_map_of_mem hy]
  have h2 := Submodule.finrank_mono hs
  rw [finrank_span_eq_card (pair_independent hx0 hxy), Fintype.card_fin] at h2
  exact h2

/-- A plane section of a space of dimension at most three. -/
theorem three_dim {F : Submodule ℝ (J → ℝ)} {W : Finset J} {u v p : J → ℝ} (hu : u ∈ F) (hv : v ∈ F)
    (hp : p ∈ F) (hu0 : ∃ j ∈ W, u j ≠ 0) (huv : ∀ a : ℝ, ¬ ∀ j ∈ W, v j = a * u j) {j0 : J}
    (hj : j0 ∈ W) (h1 : u j0 = 0) (h2 : v j0 = 0) (h3 : p j0 ≠ 0) (hd : dim F W ≤ 3) :
    dim F W = 3 ∧ ∀ y ∈ F, ∃ a b c : ℝ, ∀ j ∈ W, y j = a * p j + b * u j + c * v j := by
  have hG : ∀ y ∈ F, y j0 = 0 → y ∈ face F {j0} := fun y hy h0 =>
    mem_face.2 ⟨hy, fun j hj => by rw [mem_singleton.1 hj]; exact h0⟩
  have g1 := two_le_dim (hG u hu h1) (hG v hv h2) hu0 huv
  have g2 : dim (face F {j0}) W < dim F W := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (Submodule.map_mono fun y hy => (mem_face.1 hy).1) fun e => ?_)
    have h4 : res W p ∈ (face F {j0}).map (res W) := e ▸ Submodule.mem_map_of_mem hp
    obtain ⟨y, hy, h5⟩ := h4
    refine h3 ?_
    have h6 := congrFun h5 ⟨j0, hj⟩
    rw [res_apply, res_apply] at h6
    rw [← h6]; exact (mem_face.1 hy).2 j0 (mem_singleton_self _)
  refine ⟨by omega, fun y hy => ?_⟩
  obtain ⟨b, c, h4⟩ := (dim_two_iff (hG u hu h1) (hG v hv h2) hu0 huv).1 (by omega)
    (y - (y j0 / p j0) • p) (hG _ (F.sub_mem hy (F.smul_mem _ hp)) (by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h3, sub_self]))
  refine ⟨y j0 / p j0, b, c, fun j hj => ?_⟩
  have h5 := h4 j hj
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h5
  linarith

end
end NineSites.Cone

namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom NineSites.Sep

theorem setOf_contains (l : List Mask) (m : Mask) : (setOf l).contains m = true ↔ m ∈ l := by
  rw [setOf, contains_fold (fun x => x) m l ∅]; simp

theorem traces_contains (x : Array Int) (L : Array (Array Int)) (S : Std.HashSet Mask) (m : Mask) :
    (traces (tightRows x) L S).contains m = true ↔ S.contains m = true ∨ ∃ a ∈ L, tr x a = m := by
  unfold traces
  rw [← Array.foldl_toList, contains_fold (fun a => zeros a (tightRows x) 0 ⟨0, 0, 0⟩)]
  simp only [Array.mem_toList_iff, tr]

theorem all_traces (x : Array Int) (m : Mask) : ∀ (Ls : List (Array (Array Int))) (S : Std.HashSet Mask),
    (Ls.foldl (fun S L => traces (tightRows x) L S) S).contains m = true ↔
      S.contains m = true ∨ ∃ L ∈ Ls, ∃ a ∈ L, tr x a = m
  | [], S => by simp
  | L :: Ls, S => by
    rw [List.foldl_cons, all_traces x m Ls, traces_contains]
    constructor
    · rintro ((h | h) | ⟨L', hL, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨L, List.mem_cons_self, h⟩
      · exact Or.inr ⟨L', List.mem_cons_of_mem _ hL, h⟩
    · rintro (h | ⟨L', hL, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hL with rfl | hL
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨L', hL, h⟩

/-- A checked point is a ray when its tight rows have rank 36. -/
theorem ray_of_rank {x : Array Int} (hpt : isPoint x = true) (h192 : (tightRows x).length ≤ 192)
    (hr : highRank (rowVecs (tightRows x)) (firstMask (tightRows x).length) 36 = true) :
    ∃ P ws, Tight x (tightOf x) P ws ∧ Cone.Ray (En 9) univ (vecOf 9 x) := by
  obtain ⟨P, ws, h⟩ := exists_tight x (by rwa [rows_length] at h192)
  refine ⟨P, ws, h, ?_⟩
  have hd := h.dim_le (m := firstMask (tightRows x).length) (by rw [h.all]) hr
  rw [h.all, h.image] at hd
  unfold isPoint at hpt
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hpt
  obtain ⟨⟨_, hx0⟩, hnn⟩ := hpt
  have hx0' : (0 : ℝ) < (x.getD 0 0 : ℝ) := by exact_mod_cast hx0
  have hne : ∃ q ∈ (univ : Finset (RowT 9)), vecOf 9 x q ≠ 0 := by
    by_contra hn
    push Not at hn
    have := (slack_inj (by norm_num) (matOf_mat 9 x) (funext fun q => hn q (mem_univ q))).1
    exact hx0'.ne' this
  refine ⟨vecOf_mem 9 x, fun q _ => ?_, hne, fun y hy h0 => ?_⟩
  · rw [← ev_enc, ← codeOf_row]
    exact_mod_cast of_decide_eq_true (List.all_eq_true.1 hnn _ (codeOf_mem q))
  · by_contra hn
    push Not at hn
    have hx' : vecOf 9 x ∈ face (En 9) (zset univ (vecOf 9 x)) :=
      mem_face.2 ⟨vecOf_mem 9 x, fun q hq => (mem_zset.1 hq).2⟩
    have hy' : y ∈ face (En 9) (zset univ (vecOf 9 x)) :=
      mem_face.2 ⟨hy, fun q hq => h0 q (mem_univ q) (mem_zset.1 hq).2⟩
    have h2 := two_le_dim hx' hy' hne fun a h => by
        obtain ⟨j, hj, hne⟩ := hn a
        exact hne (h j hj)
    omega

theorem sub_of_subset {m n : Mask} (h : m.toSet ⊆ n.toSet) : m.sub n = true := by
  have e : m.inter n = m := toSet_inj (by rw [toSet_inter, inter_eq_left.2 h])
  have h1 := congrArg Mask.a e
  have h2 := congrArg Mask.b e
  have h3 := congrArg Mask.c e
  simp only [Mask.inter] at h1 h2 h3
  simp [Mask.sub, h1, h2, h3]

theorem posOf_mono {P : Finset (Fin 192)} {ws : Fin 192 → RowT 9} {Y Z : Finset (RowT 9)}
    (h : Y ⊆ Z) : posOf P ws Y ⊆ posOf P ws Z := fun p hp => by
  rw [mem_posOf] at hp ⊢; exact ⟨hp.1, h hp.2⟩

section
variable {x : Array Int} {P : Finset (Fin 192)} {ws : Fin 192 → RowT 9}

theorem Tight.image_pos (h : Tight x (tightOf x) P ws) (Z : Finset (RowT 9)) :
    (posOf P ws Z).image ws = zset univ (vecOf 9 x) ∩ Z := by
  ext q
  rw [mem_image, mem_inter, ← h.image, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_posOf] at hp
    exact ⟨⟨p, hp.1, rfl⟩, hp.2⟩
  · rintro ⟨⟨p, hp, rfl⟩, h2⟩
    exact ⟨p, mem_posOf.2 ⟨hp, h2⟩, rfl⟩

theorem Tight.pos_le (h : Tight x (tightOf x) P ws) {Y Z : Finset (RowT 9)}
    (hs : posOf P ws Y ⊆ posOf P ws Z) (hY : Y ⊆ zset univ (vecOf 9 x)) : Y ⊆ Z := by
  intro q hq
  have h1 := image_subset_image (f := ws) hs
  rw [h.image_pos, h.image_pos] at h1
  exact (mem_inter.1 (h1 (mem_inter.2 ⟨hY hq, hq⟩))).2

theorem posOf_sub (Z : Finset (RowT 9)) : posOf P ws Z ⊆ P := fun p hp => (mem_posOf.1 hp).1

/-- The polygon at an edge between two points of the new orbit. -/
theorem polygon_spec (h : Tight x (tightOf x) P ws) (hray : Cone.Ray (En 9) univ (vecOf 9 x))
    {F : Array Mask} {S : Std.HashSet Mask} {p v : Array Int}
    (hp : polygon x (tightRows x) (rowVecs (tightRows x)) F S (tr x v) p = true)
    (hv : Cone.Ray (En 9) univ (vecOf 9 v)) (hn : Nbr (En 9) univ (vecOf 9 x) (vecOf 9 v))
    (hcov : ∀ b, S.contains (tr x b) = true → covered (rowVecs (tightRows x))
      (firstMask (tightRows x).length) F (setOf F.toList) (tr x b) = true) :
    ∃ y ∈ En 9, (∀ j ∈ (univ : Finset (RowT 9)), 0 ≤ y j) ∧
      zset univ y ⊆ zset univ (vecOf 9 x) ∧ zset univ y ⊆ zset univ (vecOf 9 v) ∧
      Cone.dim (face (En 9) (zset univ y)) univ = 3 ∧
      ∀ b, S.contains (tr x b) = true → Cone.Ray (En 9) univ (vecOf 9 b) →
        zset univ y ⊆ zset univ (vecOf 9 b) →
        zset univ (vecOf 9 b) = zset univ (vecOf 9 x) ∨ zset univ (vecOf 9 b) = zset univ (vecOf 9 v) := by
  unfold polygon at hp
  dsimp only at hp
  change (_ && (tr x p).sub (tr x v) && tr x p != tr x v && decide (34 ≤ (tr x p).count) &&
    highRank _ (tr x p) 34 && !S.contains (tr x p) && _) = true at hp
  simp only [Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hp
  have hrow : ∀ q : RowT 9, 0 < vecOf 9 p q ∨ (vecOf 9 p q = 0 ∧ vecOf 9 x q = 0) := by
    intro q
    have := List.all_eq_true.1 h1 _ (codeOf_mem q)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at this
    rw [codeOf_row] at this
    rw [← ev_enc, ← ev_enc]
    rcases this with h | ⟨h, h'⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨by exact_mod_cast h, by exact_mod_cast h'⟩
  have hpx : zset univ (vecOf 9 p) ⊆ zset univ (vecOf 9 x) := fun q hq => by
    rw [mem_zero] at hq ⊢
    rcases hrow q with h | h
    · exact absurd hq h.ne'
    · exact h.2
  have hs := sub_spec h2
  rw [h.trace, h.trace] at hs
  have hpv : zset univ (vecOf 9 p) ⊆ zset univ (vecOf 9 v) := h.pos_le hs hpx
  have himg : (tr x p).toSet.image ws = zset univ (vecOf 9 p) := by
    rw [h.trace, h.image_pos, inter_eq_right.2 hpx]
  have hd := h.dim_le (m := tr x p) (by rw [h.trace]; exact posOf_sub _) h5
  rw [himg] at hd
  -- a row where only `p` is positive
  obtain ⟨j0, hj0, hj1⟩ : ∃ j0 ∈ (tr x v).toSet, j0 ∉ (tr x p).toSet := by
    by_contra hn
    push Not at hn
    exact h3 (toSet_inj (Subset.antisymm (sub_spec h2) hn))
  rw [h.trace, mem_posOf, mem_zero] at hj0
  rw [h.trace, mem_posOf, mem_zero] at hj1
  have hx0 : vecOf 9 x (ws j0) = 0 := mem_zero.1 (h.image ▸ mem_image_of_mem ws hj0.1)
  have mem : ∀ {b : Array Int}, zset univ (vecOf 9 p) ⊆ zset univ (vecOf 9 b) →
      vecOf 9 b ∈ face (En 9) (zset univ (vecOf 9 p)) := fun {b} hb =>
    mem_face.2 ⟨vecOf_mem 9 b, fun j hj => mem_zero.1 (hb hj)⟩
  have hnm : ∀ a : ℝ, ¬ ∀ j ∈ (univ : Finset (RowT 9)), vecOf 9 v j = a * vecOf 9 x j :=
    hv.not_mul hn.1
  obtain ⟨hd3, hspan⟩ := three_dim (mem hpx) (mem hpv) (mem Subset.rfl) hray.ne hnm
    (mem_univ (ws j0)) hx0 hj0.2 (fun e => hj1 ⟨hj0.1, e⟩) (by omega)
  refine ⟨vecOf 9 p, vecOf_mem 9 p, fun j _ => (hrow j).elim le_of_lt fun h => h.1.ge, hpx, hpv, hd3,
    fun b hb hbr hpb => ?_⟩
  by_cases hbx : zset univ (vecOf 9 b) = zset univ (vecOf 9 x)
  · exact Or.inl hbx
  right
  have hpT : (tr x p).toSet ⊆ (tr x b).toSet := by
    rw [h.trace, h.trace]; exact posOf_mono hpb
  have hTP : (tr x b).toSet ⊆ P := by rw [h.trace]; exact posOf_sub _
  obtain ⟨n, hn1, hn2⟩ : ∃ n ∈ F, (tr x b).toSet ⊆ n.toSet := by
    have hc := hcov b hb
    simp only [covered, Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · exfalso
      refine hbx (hray.eq_of_subset hbr ?_)
      refine h.pos_le ?_ Subset.rfl
      rw [← h.trace b, hc, h.all]; exact posOf_sub _
    · have := card_le_card hpT
      rw [← count_eq, ← count_eq] at this
      omega
    · exact ⟨_, by simpa using (setOf_contains _ _).1 hc, Subset.rfl⟩
    · exfalso
      have h8 := h.dim_ge hTP (by norm_num) hc
      have h9 : Cone.dim (face (En 9) ((tr x b).toSet.image ws)) univ ≤
          Cone.dim (face (En 9) (zset univ (vecOf 9 p))) univ := by
        refine dim_mono (fun y hy => ?_) _
        rw [mem_face] at hy ⊢
        refine ⟨hy.1, fun j hj => hy.2 j ?_⟩
        rw [← himg] at hj
        exact image_subset_image hpT hj
      omega
    · obtain ⟨n, hn, hs⟩ := Array.any_eq_true'.1 hc
      exact ⟨n, hn, sub_spec hs⟩
  have hnT : n = tr x v := by
    have := Array.all_eq_true_iff_forall_mem.1 h7 n hn1
    rw [show (zeros p (tightRows x) 0 ⟨0, 0, 0⟩).sub n = true from
      sub_of_subset (hpT.trans hn2)] at this
    simpa using this
  rw [hnT] at hn2
  obtain ⟨a, c1, c2, habc⟩ := hspan _ (mem hpb)
  have hT0 : ∀ j ∈ (tr x v).toSet, vecOf 9 b (ws j) = a * vecOf 9 p (ws j) := by
    intro j hj
    rw [h.trace, mem_posOf, mem_zero] at hj
    have hxj : vecOf 9 x (ws j) = 0 := mem_zero.1 (h.image ▸ mem_image_of_mem ws hj.1)
    rw [habc _ (mem_univ _), hxj, hj.2]; ring
  have ha : a = 0 := by
    by_contra ha
    have e : tr x b = tr x p := by
      refine toSet_inj (Subset.antisymm (fun j hj => ?_) hpT)
      have h8 := hT0 j (hn2 hj)
      rw [h.trace, mem_posOf, mem_zero] at hj ⊢
      rw [hj.2] at h8
      exact ⟨hj.1, (mul_eq_zero.1 h8.symm).resolve_left ha⟩
    rw [e, h6] at hb
    exact absurd hb (by simp)
  refine hn.eq_of_trace hray hv hbr hbx ?_
  rw [trace_eq, trace_eq]
  intro q hq
  obtain ⟨hq1, hq2⟩ := mem_inter.1 hq
  refine mem_inter.2 ⟨hq1, ?_⟩
  rw [← h.image] at hq1
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hq1
  rw [mem_zero, hT0 j (by rw [h.trace, mem_posOf]; exact ⟨hj, hq2⟩), ha, zero_mul]

end

end NineSites.Topo
