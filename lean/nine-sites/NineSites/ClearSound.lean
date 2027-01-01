import NineSites.RankSound
import NineSites.Remove
import NineSites.BudgetSound

set_option autoImplicit false

/-! # Removal of facets one after another -/
namespace NineSites.Topo
open Finset Module NineSites.Sep

variable {vs : Array (Array Int)}

/-- `m` is the set of rows that vanish on a set of vectors. -/
def IsFlat (vs : Array (Array Int)) (m : Mask) : Prop :=
  ∃ S : Set V37, ∀ p < 192, m.has p = true ↔ p < vs.size ∧ ∀ X ∈ S, fn (vs.getD p #[]) X = 0

theorem IsFlat.inter {m n : Mask} (h : IsFlat vs m) (h' : IsFlat vs n) : IsFlat vs (m.inter n) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨S', h'⟩ := h'
  refine ⟨S ∪ S', fun p hp => ?_⟩
  rw [has_inter, Bool.and_eq_true, h p hp, h' p hp]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, h3⟩
    exact ⟨h1, fun X hX => hX.elim (h2 X) (h3 X)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun X hX => h2 X (Or.inl hX)⟩, h1, fun X hX => h2 X (Or.inr hX)⟩

/-- Rows as vectors. Unused positions give independent vectors. -/
noncomputable def rowV (vs : Array (Array Int)) (p : Fin 192) : Dual ℝ V37 × (Fin 192 → ℝ) :=
  if p.val < vs.size then (fn (vs.getD p #[]), 0) else (0, Pi.single p 1)

theorem IsFlat.flat {m : Mask} (h : IsFlat vs m) : Flat (rowV vs) m.toSet := by
  obtain ⟨S, h⟩ := h
  intro j hj
  rw [mem_toSet, h j j.isLt]
  have key : ∀ f : (Dual ℝ V37 × (Fin 192 → ℝ)) →ₗ[ℝ] ℝ, (∀ p ∈ m.toSet, f (rowV vs p) = 0) →
      f (rowV vs j) = 0 := by
    intro f hf
    have : sp (rowV vs) m.toSet ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hf p (mem_coe.1 hp)
    exact this hj
  have hlt : j.val < vs.size := by
    by_contra hn
    have h1 := key ((LinearMap.proj j).comp (LinearMap.snd ℝ _ _)) fun p hp => by
      have h2 := ((h p p.isLt).1 (mem_toSet.1 hp)).1
      simp [rowV, h2]
    simp [rowV, hn] at h1
  refine ⟨hlt, fun X hX => ?_⟩
  have h1 := key ((LinearMap.applyₗ X).comp (LinearMap.fst ℝ _ _)) fun p hp => by
    obtain ⟨h2, h3⟩ := (h p p.isLt).1 (mem_toSet.1 hp)
    simpa [rowV, h2] using h3 X hX
  simpa [rowV, hlt] using h1

theorem rk_rowV {m : Mask} (h : IsFlat vs m) (h192 : vs.size ≤ 192) : rk (rowV vs) m.toSet ≤
    finrank ℝ (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) ''
      {q | q < vs.size ∧ m.has q = true})) := by
  have : sp (rowV vs) m.toSet ≤ (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) ''
      {q | q < vs.size ∧ m.has q = true})).map (LinearMap.inl ℝ (Dual ℝ V37) (Fin 192 → ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := mem_toSet.1 (mem_coe.1 hp)
    obtain ⟨S, h⟩ := h
    have h2 := ((h p p.isLt).1 h1).1
    refine ⟨fn (vs.getD p #[]), Submodule.subset_span ⟨p, ⟨h2, h1⟩, rfl⟩, ?_⟩
    simp [rowV, h2]
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_map_le _ _)

/-- The rows are nonzero vectors with 37 entries. -/
structure Rows (vs : Array (Array Int)) : Prop where
  le : vs.size ≤ 192
  size : ∀ q < vs.size, (vs.getD q #[]).size = 37
  ne : ∀ q < vs.size, fn (vs.getD q #[]) ≠ 0

theorem Rows.rowV_ne (h : Rows vs) (p : Fin 192) : rowV vs p ≠ 0 := by
  unfold rowV
  by_cases hp : p.val < vs.size
  · rw [ite_eq_left hp]; intro e; exact h.ne p hp (congrArg Prod.fst e)
  · rw [ite_eq_right hp]; intro e
    have := congrFun (congrArg Prod.snd e) p
    simp at this

theorem vanishes_filter (h : Rows vs) {l : List Mask} (hl : ∀ m ∈ l, IsFlat vs m) {k : ℕ}
    (hv : Vanishes (Cx (l.filter fun m => !lowRank vs m (k + 1))) (k + 1)) :
    Vanishes (Cx l) (k + 1) := by
  have h1 := vanishes_of_rank h.rowV_ne k ((l.filter fun m => !lowRank vs m (k + 1)).map Mask.toSet)
    (fun Z hZ => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
      exact (hl m (List.mem_filter.1 hm).1).flat) hv
    ((l.filter fun m => lowRank vs m (k + 1)).map Mask.toSet) (fun Z hZ => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
      obtain ⟨hm, hr⟩ := List.mem_filter.1 hm
      refine ⟨(hl m hm).flat, Nat.le_of_lt_succ (lt_of_le_of_lt (rk_rowV (hl m hm) h.le)
        (lowRank_spec h.size k.succ_pos hr))⟩)
  have e : {Z | Z ∈ (l.filter fun m => lowRank vs m (k + 1)).map Mask.toSet ++
      (l.filter fun m => !lowRank vs m (k + 1)).map Mask.toSet} = {Z | Z ∈ l.map Mask.toSet} := by
    ext Z
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro (⟨m, ⟨h1, _⟩, h2⟩ | ⟨m, ⟨h1, _⟩, h2⟩) <;> exact ⟨m, h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      cases h3 : lowRank vs m (k + 1)
      · exact Or.inr ⟨m, ⟨h1, by simp [h3]⟩, h2⟩
      · exact Or.inl ⟨m, ⟨h1, h3⟩, h2⟩
  rw [e] at h1
  exact h1

theorem mem_links {x : Mask} {k : ℕ} {l : List Mask} {m : Mask} :
    m ∈ links x k l ↔ ∃ y ∈ l, x.inter y = m ∧ k ≤ m.count := by
  unfold links
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, h⟩
    dsimp only at h
    split_ifs at h with h1
    simp only [Option.some.injEq] at h
    subst h; exact ⟨y, hy, rfl, h1⟩
  · rintro ⟨y, hy, rfl, h⟩
    exact ⟨y, hy, by simp [h]⟩

theorem vanishes_links {x : Mask} {k : ℕ} {l : List Mask} (h : Vanishes (Cx (links x k l)) k) :
    Vanishes (Gen ((x.toSet ∩ ·) '' {Z | Z ∈ l.map Mask.toSet})) k := by
  refine h.congr ?_ ?_
  · rintro τ ⟨_, ⟨Z, hZ, rfl⟩, hs⟩ hc
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
    have hs : τ ⊆ x.toSet ∩ m.toSet := hs
    rw [← toSet_inter] at hs
    refine mem_cx.2 ⟨x.inter m, mem_links.2 ⟨m, hm, rfl, ?_⟩, hs⟩
    rw [count_eq, ← hc]; exact card_le_card hs
  · intro τ hτ _
    obtain ⟨m, hm, hs⟩ := mem_cx.1 hτ
    obtain ⟨y, hy, rfl, _⟩ := mem_links.1 hm
    rw [toSet_inter] at hs
    exact ⟨_, ⟨y.toSet, List.mem_map_of_mem hy, rfl⟩, hs⟩

theorem vanishes_cons {x : Mask} {k : ℕ} {l : List Mask} (h1 : Vanishes (Cx l) (k + 1))
    (h2 : Vanishes (Cx (links x k l)) k) : Vanishes (Cx (x :: l)) (k + 1) := by
  have h3 := vanishes_split h1 (vanishes_links h2)
  unfold Cx
  rw [List.map_cons, gen_cons]; exact h3

theorem vanishes_short {l : List Mask} {k : ℕ} (hk : 0 < k) (h : l.length ≤ k) :
    Vanishes (Cx l) k := vanishes_few k _ hk (by simpa using h)

theorem maxima_spec (k : ℕ) : ∀ (l : List Mask) (kept : Array Mask),
    (∀ m ∈ maxima k l kept, m ∈ l ∨ m ∈ kept) ∧ (∀ m ∈ kept, m ∈ maxima k l kept) ∧
    ∀ m ∈ l, m.count < k ∨ ∃ n ∈ maxima k l kept, m.sub n = true := by
  intro l
  induction l with
  | nil => exact fun kept => ⟨fun m h => Or.inr h, fun m h => h, fun m h => absurd h (by simp)⟩
  | cons z l ih =>
    intro kept
    rw [maxima]
    split_ifs with h1 h2
    · obtain ⟨a, b, c⟩ := ih kept
      refine ⟨fun m h => (a m h).imp_left (List.mem_cons_of_mem _), b, fun m h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl h1
      · exact c m h
    · obtain ⟨a, b, c⟩ := ih kept
      refine ⟨fun m h => (a m h).imp_left (List.mem_cons_of_mem _), b, fun m h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨n, hn, hs⟩ := Array.any_eq_true'.1 h2
        exact Or.inr ⟨n, b n hn, hs⟩
      · exact c m h
    · obtain ⟨a, b, c⟩ := ih (kept.push z)
      refine ⟨fun m h => ?_, fun m h => b m (Array.mem_push.2 (Or.inl h)), fun m h => ?_⟩
      · rcases a m h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases Array.mem_push.1 h with h | rfl
          · exact Or.inr h
          · exact Or.inl List.mem_cons_self
      · rcases List.mem_cons.1 h with rfl | h
        · refine Or.inr ⟨m, b m (Array.mem_push.2 (Or.inr rfl)), ?_⟩
          simp [Mask.sub]
        · exact c m h

theorem buckets_spec (m : Mask) : ∀ (l : List Mask) (A : Array (List Mask)), A.size = 193 →
    ((∃ b ∈ (buckets l A).toList, m ∈ b) ↔ m ∈ l ∨ ∃ b ∈ A.toList, m ∈ b)
  | [], A, _ => by simp [buckets]
  | z :: l, A, hA => by
    have hz : z.count < A.size := by
      rw [hA, count_eq]
      exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
    rw [buckets, buckets_spec m l _ (by simpa using hA), List.mem_cons]
    have key : (∃ b ∈ (A.modify z.count (z :: ·)).toList, m ∈ b) ↔ m = z ∨ ∃ b ∈ A.toList, m ∈ b := by
      simp only [Array.mem_toList_iff, Array.mem_iff_getElem]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hm⟩
        rw [Array.getElem_modify] at hm
        have hi' : i < A.size := by simpa using hi
        split_ifs at hm with h
        · rcases List.mem_cons.1 hm with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨_, ⟨i, hi', rfl⟩, h1⟩
        · exact Or.inr ⟨_, ⟨i, hi', rfl⟩, hm⟩
      · rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, hm⟩)
        · refine ⟨_, ⟨m.count, by simpa using hz, rfl⟩, ?_⟩
          rw [Array.getElem_modify, ite_eq_left rfl]; exact List.mem_cons_self
        · refine ⟨_, ⟨i, by simpa using hi, rfl⟩, ?_⟩
          rw [Array.getElem_modify]
          split_ifs
          · exact List.mem_cons_of_mem _ hm
          · exact hm
    rw [key]; tauto

theorem mem_foldl_append (m : Mask) : ∀ (L : List (List Mask)) (acc : List Mask),
    m ∈ L.foldl (fun acc b => b ++ acc) acc ↔ m ∈ acc ∨ ∃ b ∈ L, m ∈ b
  | [], acc => by simp
  | b :: L, acc => by
    rw [List.foldl_cons, mem_foldl_append m L, List.mem_append]
    simp only [List.mem_cons, exists_eq_or_imp]; tauto

theorem mem_byCount {l : List Mask} {m : Mask} : m ∈ byCount l ↔ m ∈ l := by
  unfold byCount
  rw [mem_foldl_append, buckets_spec m l _ (by simp)]
  constructor
  · rintro (h | h | ⟨b, hb, h⟩)
    · exact absurd h (by simp)
    · exact h
    · rw [Array.mem_toList_iff, Array.mem_replicate] at hb
      rw [hb.2] at h; exact absurd h (by simp)
  · exact fun h => Or.inr (Or.inl h)

theorem mem_max {k : ℕ} {l : List Mask} {m : Mask}
    (h : m ∈ (maxima k (byCount l) #[]).toList.reverse) : m ∈ l := by
  rw [List.mem_reverse, Array.mem_toList_iff] at h
  exact mem_byCount.1 (((maxima_spec k (byCount l) #[]).1 m h).resolve_right (by simp))

theorem vanishes_max {l : List Mask} {k : ℕ}
    (h : Vanishes (Cx (maxima k (byCount l) #[]).toList.reverse) k) : Vanishes (Cx l) k := by
  obtain ⟨a, _, c⟩ := maxima_spec k (byCount l) #[]
  refine h.congr ?_ ?_
  · intro τ hτ hc
    obtain ⟨m, hm, hs⟩ := mem_cx.1 hτ
    rcases c m (mem_byCount.2 hm) with h1 | ⟨n, hn, h1⟩
    · rw [count_eq] at h1
      have := card_le_card hs
      omega
    · exact mem_cx.2 ⟨n, by simpa using hn, hs.trans (sub_spec h1)⟩
  · intro τ hτ _
    obtain ⟨m, hm, hs⟩ := mem_cx.1 hτ
    exact mem_cx.2 ⟨m, mem_max hm, hs⟩

theorem peel_sound {f : List Mask → Bool} {k : ℕ}
    (hf : ∀ l, (∀ m ∈ l, IsFlat vs m) → f l = true → Vanishes (Cx l) k) :
    ∀ l : List Mask, (∀ m ∈ l, IsFlat vs m) → peel f (k + 1) l = true → Vanishes (Cx l) (k + 1)
  | [], _, _ => vanishes_short k.succ_pos (by simp)
  | x :: l, hl, h => by
    unfold peel at h
    split_ifs at h with h1
    · exact vanishes_short k.succ_pos (by simpa using h1)
    rw [Bool.and_eq_true] at h
    have hl' : ∀ m ∈ l, IsFlat vs m := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    refine vanishes_cons (peel_sound hf l hl' h.2) (hf _ (fun m hm => ?_) h.1)
    obtain ⟨y, hy, rfl, _⟩ := mem_links.1 hm
    exact (hl x List.mem_cons_self).inter (hl' y hy)

theorem clears_sound (hR : Rows vs) : ∀ (fuel : ℕ) (l : List Mask) (k : ℕ),
    (∀ m ∈ l, IsFlat vs m) → clears vs fuel l k = true → Vanishes (Cx l) k := by
  intro fuel
  induction fuel with
  | zero => intro l k _ h; simp [clears] at h
  | succ fuel ih =>
    intro l k hl h
    rw [clears] at h
    by_cases h1 : k = 0
    · rw [ite_eq_left h1] at h; exact absurd h (by simp)
    rw [ite_eq_right h1] at h
    by_cases h2 : l.length ≤ k
    · exact vanishes_short (Nat.pos_of_ne_zero h1) h2
    rw [ite_eq_right h2] at h
    dsimp only at h
    refine vanishes_max ?_
    have hfl : ∀ m ∈ (maxima k (byCount l) #[]).toList.reverse, IsFlat vs m := fun m hm =>
      hl m (mem_max hm)
    generalize (maxima k (byCount l) #[]).toList.reverse = fs at h hfl ⊢
    by_cases h3 : fs.length ≤ k
    · exact vanishes_short (Nat.pos_of_ne_zero h1) h3
    rw [ite_eq_right h3] at h
    by_cases h4 : ((meetAll fs (~~~0) (~~~0) (~~~0)).a != 0 ||
        (meetAll fs (~~~0) (~~~0) (~~~0)).b != 0 ||
        (meetAll fs (~~~0) (~~~0) (~~~0)).c != 0) = true
    · obtain ⟨v, hv⟩ := exists_mem h4
      exact vanishes_core fun m hm => (meetAll_eq fs _ _ _ m hm).1 hv
    rw [ite_eq_right h4] at h
    by_cases h5 : (decide (fs.length ≤ 150) && proveIn 1000 fs k 3000000 != 0) = true
    · rw [Bool.and_eq_true, bne_iff_ne] at h5
      exact proveIn_sound _ _ _ _ h5.2
    rw [ite_eq_right h5] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
    refine vanishes_filter hR hfl ?_
    have hgl : ∀ m ∈ fs.filter fun m => !lowRank vs m (k + 1), IsFlat vs m := fun m hm =>
      hfl m (List.mem_filter.1 hm).1
    generalize (fs.filter fun m => !lowRank vs m (k + 1)) = gs at h hgl ⊢
    by_cases h6 : gs.length ≤ k + 1
    · exact vanishes_short k.succ_pos h6
    rw [ite_eq_right h6] at h
    by_cases h7 : (decide (gs.length ≤ 150) && decide (gs.length < fs.length) &&
        proveIn 1000 gs (k + 1) 3000000 != 0) = true
    · rw [Bool.and_eq_true, bne_iff_ne] at h7
      exact proveIn_sound _ _ _ _ h7.2
    rw [ite_eq_right h7] at h
    exact peel_sound (fun l hl' h' => ih l k hl' h') gs hgl h

/-- The facets of a list may be treated separately. -/
theorem vanishes_parts (hR : Rows vs) {k fuel : ℕ} (F : Array Mask) (hF : ∀ m ∈ F, IsFlat vs m)
    (h : ∀ i < F.size, clears vs fuel (links (F.getD i default) k (F.toList.drop (i + 1))) k = true) :
    Vanishes (Cx F.toList) (k + 1) := by
  have key : ∀ d i, i + d = F.size → Vanishes (Cx (F.toList.drop i)) (k + 1) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      exact vanishes_short k.succ_pos (by simp)
    | succ d ih =>
      intro i hi
      have hi' : i < F.size := by omega
      have hF' : ∀ m ∈ F.toList.drop (i + 1), IsFlat vs m := fun m hm =>
        hF m (by simpa using List.mem_of_mem_drop hm)
      have e : F.getD i default = F.toList[i]'(by simpa using hi') := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi']; simp
      rw [List.drop_eq_getElem_cons (by simpa using hi'), ← e]
      refine vanishes_cons (ih (i + 1) (by omega)) (clears_sound hR fuel _ k (fun m hm => ?_) (h i hi'))
      obtain ⟨y, hy, rfl, _⟩ := mem_links.1 hm
      refine IsFlat.inter (hF _ ?_) (hF' y hy)
      rw [e]; simp
  simpa using key F.size 0 (by omega)

theorem partsOk_spec : ∀ (n : ℕ) (l : List Mask), partsOk vs n l = true →
    ∀ i < n, i < l.length → clears vs 60 (links (l.getD i default) 33 (l.drop (i + 1))) 33 = true
  | 0, _, _, i, hi, _ => absurd hi (by omega)
  | n + 1, [], _, i, _, hi => absurd hi (by simp)
  | n + 1, m :: l, h, i, hi, hl => by
    rw [partsOk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := partsOk_spec n l h.2 i (by omega) (by simpa using hl)
      simpa using this

end NineSites.Topo
