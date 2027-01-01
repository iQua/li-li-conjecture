import NineSites.TurnSound
import NineSites.TraverseSound
import NineSites.Transport

set_option autoImplicit false

/-! # Rays put aside: the homology of the wall -/
namespace NineSites.Topo
open Finset NineSites.Cone NineSites.Sep

/-! ### Families with the same large faces -/

/-- `A` has the same faces with at least `k` elements as `B`. -/
structure Core (k : ℕ) (A B : Set (Finset (Fin 192))) : Prop where
  sub : ∀ Z ∈ A, ∃ Y ∈ B, Z ⊆ Y
  sup : ∀ Z ∈ B, k ≤ Z.card → ∃ Y ∈ A, Z ⊆ Y

theorem Core.vanishes {k : ℕ} {A B : Set (Finset (Fin 192))} (h : Core k A B) (hA : Vanishes (Gen A) k) :
    Vanishes (Gen B) k := by
  refine hA.congr ?_ ?_
  · rintro τ ⟨Z, hZ, hs⟩ hc
    obtain ⟨Y, hY, h1⟩ := h.sup Z hZ (hc ▸ card_le_card hs)
    exact ⟨Y, hY, hs.trans h1⟩
  · rintro τ ⟨Z, hZ, hs⟩ _
    obtain ⟨Y, hY, h1⟩ := h.sub Z hZ
    exact ⟨Y, hY, hs.trans h1⟩

theorem Core.trans {k : ℕ} {A B C : Set (Finset (Fin 192))} (h : Core k A B) (h' : Core k B C) : Core k A C := by
  refine ⟨fun Z hZ => ?_, fun Z hZ hc => ?_⟩
  · obtain ⟨Y, hY, h1⟩ := h.sub Z hZ
    obtain ⟨X, hX, h2⟩ := h'.sub Y hY
    exact ⟨X, hX, h1.trans h2⟩
  · obtain ⟨Y, hY, h1⟩ := h'.sup Z hZ hc
    obtain ⟨X, hX, h2⟩ := h.sup Y hY (hc.trans (card_le_card h1))
    exact ⟨X, hX, h1.trans h2⟩

namespace Cells

theorem near_spec (k x y : UInt64) : ∀ (l s : Cells) (Z : Finset (Fin 192)), Z ∈ (near k x y l s).fam ↔
    Z ∈ s.fam ∨ ∃ Y ∈ l.fam, Z = Y ∩ Two x y ∧ k.toNat ≤ Z.card
  | nil, s, Z => by simp [near, fam]
  | cons a b l, s, Z => by
    unfold near
    split_ifs with h
    · rw [UInt64.lt_iff_toNat_lt, two_card, two_and] at h
      rw [near_spec k x y l]
      simp only [fam, List.mem_cons, exists_eq_or_imp]
      refine or_congr_right ⟨Or.inr, fun h1 => h1.resolve_left ?_⟩
      rintro ⟨rfl, h2⟩; omega
    · rw [UInt64.lt_iff_toNat_lt, two_card, two_and, not_lt] at h
      rw [near_spec k x y l]
      simp only [fam, List.mem_cons, exists_eq_or_imp, two_and]
      constructor
      · rintro ((rfl | h1) | h1)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | ⟨rfl, _⟩ | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h1

theorem near_core (k : ℕ) (x y : UInt64) (l : Cells) :
    Core k {Z | Z ∈ (near k.toUInt64 x y l nil).fam} (l.cutTo (Two x y)) := by
  refine ⟨fun Z hZ => ?_, ?_⟩
  · rcases (near_spec _ x y l nil Z).1 hZ with h | ⟨Y, hY, rfl, _⟩
    · simp [fam] at h
    · exact ⟨_, ⟨Y, hY, rfl⟩, Subset.rfl⟩
  · rintro _ ⟨Y, hY, rfl⟩ hc
    exact ⟨_, (near_spec _ x y l nil _).2 (Or.inr ⟨Y, hY, rfl, (toUInt64_le k).trans hc⟩), Subset.rfl⟩

theorem two_lt (a b : UInt64) : (Two a b).card < 193 := by
  have h := card_le_univ (Two a b)
  rw [Fintype.card_fin] at h
  exact Nat.lt_succ_of_le h

theorem modify_spec (a b : UInt64) {N n : ℕ} (hn : n < N) (t : Array Cells) (ht : t.size = N)
    (Z : Finset (Fin 192)) : (∃ i < N, Z ∈ ((t.modify n (cons a b)).getD i nil).fam) ↔
      Z = Two a b ∨ ∃ i < N, Z ∈ (t.getD i nil).fam := by
  constructor
  · rintro ⟨i, hi, h⟩
    rw [getD_modify] at h
    split_ifs at h
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · refine ⟨n, hn, ?_⟩
      rw [getD_modify, ite_eq_left ⟨rfl, by omega⟩]
      exact List.mem_cons.2 (Or.inl h)
    · refine ⟨i, hi, ?_⟩
      rw [getD_modify]
      split_ifs
      · exact List.mem_cons_of_mem _ h
      · exact h

theorem buckets_spec {N : ℕ} (f : UInt64 → UInt64 → ℕ) (hf : ∀ a b, f a b < N) : ∀ (l : Cells) (t : Array Cells),
    t.size = N → (buckets f l t).size = N ∧
      ∀ Z, (∃ i < N, Z ∈ ((buckets f l t).getD i nil).fam) ↔ Z ∈ l.fam ∨ ∃ i < N, Z ∈ (t.getD i nil).fam
  | nil, t, ht => by
    unfold buckets
    exact ⟨ht, fun Z => (or_iff_right (by simp [fam])).symm⟩
  | cons a b l, t, ht => by
    unfold buckets
    obtain ⟨h1, h2⟩ := buckets_spec f hf l (t.modify (f a b) (cons a b)) (by rw [Array.size_modify]; exact ht)
    refine ⟨h1, fun Z => ?_⟩
    rw [h2, modify_spec a b (hf a b) t ht]
    show _ ↔ Z ∈ Two a b :: l.fam ∨ _
    rw [List.mem_cons, or_assoc, or_left_comm]

theorem outside_spec (s : Cells) : ∀ (c r : Cells), (∀ Z ∈ (outside s c r).fam, Z ∈ r.fam ∨ Z ∈ c.fam) ∧
    (∀ Z ∈ r.fam, Z ∈ (outside s c r).fam) ∧
      ∀ Z ∈ c.fam, (∃ Y ∈ s.fam, Z ⊆ Y) ∨ Z ∈ (outside s c r).fam
  | nil, r => ⟨fun _ h => Or.inl h, fun _ h => h, by simp [fam]⟩
  | cons a b l, r => by
    unfold outside
    split_ifs with h
    · obtain ⟨i1, i2, i3⟩ := outside_spec s l r
      refine ⟨fun Z hZ => (i1 Z hZ).imp_right (List.mem_cons_of_mem _), i2, fun Z hZ => ?_⟩
      rcases List.mem_cons.1 hZ with rfl | hZ
      · exact Or.inl (covers_spec h)
      · exact i3 Z hZ
    · obtain ⟨i1, i2, i3⟩ := outside_spec s l (cons a b r)
      refine ⟨fun Z hZ => ?_, fun Z hZ => i2 Z (List.mem_cons_of_mem _ hZ), fun Z hZ => ?_⟩
      · rcases i1 Z hZ with h1 | h1
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.1 hZ with rfl | hZ
        · exact Or.inr (i2 _ List.mem_cons_self)
        · exact i3 Z hZ

theorem pour_spec : ∀ (c s : Cells) (Z : Finset (Fin 192)), Z ∈ (pour c s).fam ↔ Z ∈ c.fam ∨ Z ∈ s.fam
  | nil, s, Z => by simp [pour, fam]
  | cons a b l, s, Z => by
    unfold pour
    rw [pour_spec l]
    simp only [fam, List.mem_cons]
    tauto

theorem extend_spec (k : UInt64) (c s : Cells) : (∀ Z ∈ (extend k c s).fam, Z ∈ c.fam ∨ Z ∈ s.fam) ∧
    (∀ Z ∈ s.fam, Z ∈ (extend k c s).fam) ∧
      ∀ Z ∈ c.fam, Z.card < k.toNat ∨ ∃ Y ∈ (extend k c s).fam, Z ⊆ Y := by
  unfold extend
  split
  · exact ⟨fun _ h => Or.inr h, fun _ h => h, by simp [fam]⟩
  obtain ⟨o1, -, o3⟩ := outside_spec s c nil
  split
  · rename_i h
    rw [h] at o3
    refine ⟨fun _ h => Or.inr h, fun _ h => h, fun Z hZ => Or.inr ((o3 Z hZ).resolve_right (by simp [fam]))⟩
  · obtain ⟨m1, -, m3⟩ := merge_spec k (outside s c nil) nil
    have key : ∀ Z, Z ∈ (pour (pour s nil) ((outside s c nil).merge k nil)).fam ↔
        Z ∈ s.fam ∨ Z ∈ ((outside s c nil).merge k nil).fam := fun Z => by
      rw [pour_spec, pour_spec]; simp [fam]
    refine ⟨fun Z hZ => ?_, fun Z hZ => (key Z).2 (Or.inl hZ), fun Z hZ => ?_⟩
    · rcases (key Z).1 hZ with h | h
      · exact Or.inr h
      · rcases m1 Z h with h | h
        · exact Or.inl ((o1 Z h).resolve_left (by simp [fam]))
        · simp [fam] at h
    · rcases o3 Z hZ with ⟨Y, hY, h⟩ | h
      · exact Or.inr ⟨Y, (key Y).2 (Or.inl hY), h⟩
      · exact (m3 Z h).imp_right fun ⟨Y, hY, h⟩ => ⟨Y, (key Y).2 (Or.inr hY), h⟩

theorem foldr_spec (k : ℕ) (L : List Cells) :
    (∀ Z ∈ (L.foldr (fun c s => c.extend k.toUInt64 s) nil).fam, ∃ c ∈ L, Z ∈ c.fam) ∧
      ∀ c ∈ L, ∀ Z ∈ c.fam, k ≤ Z.card → ∃ Y ∈ (L.foldr (fun c s => c.extend k.toUInt64 s) nil).fam, Z ⊆ Y := by
  induction L with
  | nil => exact ⟨fun Z h => absurd h (by simp [fam]), by simp⟩
  | cons c L ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [List.foldr_cons]
    obtain ⟨m1, m2, m3⟩ := extend_spec k.toUInt64 c (L.foldr (fun c s => c.extend k.toUInt64 s) nil)
    refine ⟨fun Z hZ => ?_, fun c' hc' Z hZ hk => ?_⟩
    · rcases m1 Z hZ with h | h
      · exact ⟨c, List.mem_cons_self, h⟩
      · obtain ⟨c', h4, h5⟩ := i1 Z h
        exact ⟨c', List.mem_cons_of_mem _ h4, h5⟩
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · rcases m3 Z hZ with h | h
        · have := toUInt64_le k; omega
        · exact h
      · obtain ⟨Y, hY, h4⟩ := i2 c' hc' Z hZ hk
        exact ⟨Y, m2 Y hY, h4⟩

theorem size_lt (a b : UInt64) : (pop64 a + pop64 b).toNat < 193 := by
  rw [two_card]; exact two_lt a b

theorem tops_core' (k : ℕ) (f : UInt64 → UInt64 → ℕ) {N : ℕ} (hf : ∀ a b, f a b < N) (l : Cells) :
    Core k {Z | Z ∈ ((l.buckets f (Array.replicate N nil)).foldr (fun c s => c.extend k.toUInt64 s) nil).fam}
      {Z | Z ∈ l.fam} := by
  rw [← Array.foldr_toList]
  obtain ⟨h1, h2⟩ := buckets_spec f hf l (Array.replicate N nil) Array.size_replicate
  have h3 : ∀ Z, Z ∈ l.fam ↔ ∃ c ∈ (l.buckets f (Array.replicate N nil)).toList, Z ∈ c.fam := by
    intro Z
    have h4 : ¬ ∃ i < N, Z ∈ ((Array.replicate N nil).getD i nil).fam := by
      rintro ⟨i, hi, h⟩
      rw [getD_lt _ _ (by rw [Array.size_replicate]; exact hi), Array.getElem_replicate] at h
      exact absurd h (by simp [fam])
    rw [← or_iff_left (a := Z ∈ l.fam) h4, ← h2]
    generalize l.buckets f (Array.replicate N nil) = t at h1
    constructor
    · rintro ⟨i, hi, h⟩
      rw [getD_lt _ _ (by omega)] at h
      exact ⟨_, Array.getElem_mem_toList _, h⟩
    · rintro ⟨c, hc, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hi' : i < t.size := by simpa using hi
      refine ⟨i, by omega, ?_⟩
      rw [getD_lt _ _ hi']; simpa using h
  generalize (l.buckets f (Array.replicate N nil)).toList = L at h3
  obtain ⟨k1, k2⟩ := foldr_spec k L
  refine ⟨fun Z hZ => ⟨Z, (h3 Z).2 (k1 Z hZ), Subset.rfl⟩, fun Z hZ hk => ?_⟩
  obtain ⟨c, hc, h⟩ := (h3 Z).1 hZ
  exact k2 c hc Z h hk

theorem tops_core (k : ℕ) (l : Cells) : Core k {Z | Z ∈ (tops k.toUInt64 l).fam} {Z | Z ∈ l.fam} :=
  tops_core' k _ size_lt l

/-! ### Shelves -/

/-- The sets of a shelf in one list. -/
def _root_.NineSites.Topo.Shelf.cells : Shelf → Cells
  | .nil => nil
  | .one a b l => cons a b l.cells
  | .four a b c d e f g h l => cons a b (cons c d (cons e f (cons g h l.cells)))

theorem put_spec (k x y a b : UInt64) (l : Cells) (Z : Finset (Fin 192)) : Z ∈ (put k x y a b l).fam ↔
    (Z = Two a b ∩ Two x y ∧ k.toNat ≤ Z.card) ∨ Z ∈ l.fam := by
  unfold put
  split_ifs with h
  · rw [UInt64.lt_iff_toNat_lt, two_card, two_and] at h
    refine (or_iff_right ?_).symm
    rintro ⟨rfl, h2⟩; omega
  · rw [UInt64.lt_iff_toNat_lt, two_card, two_and, not_lt] at h
    simp only [fam, List.mem_cons, two_and]
    refine or_congr_left ⟨?_, And.left⟩
    rintro rfl; exact ⟨rfl, h⟩

theorem each_spec {f : UInt64 → UInt64 → Cells → Cells} {P : Finset (Fin 192) → Finset (Fin 192) → Prop}
    (hf : ∀ a b l Z, Z ∈ (f a b l).fam ↔ P (Two a b) Z ∨ Z ∈ l.fam) : ∀ (l : Shelf) (s : Cells)
    (Z : Finset (Fin 192)), Z ∈ (l.each f s).fam ↔ Z ∈ s.fam ∨ ∃ Y ∈ l.cells.fam, P Y Z
  | .nil, s, Z => by simp [Shelf.each, Shelf.cells, fam]
  | .one a b l, s, Z => by
    unfold Shelf.each Shelf.cells
    rw [each_spec hf l, hf]
    simp only [fam, List.mem_cons, exists_eq_or_imp]
    tauto
  | .four a b c d e f' g h l, s, Z => by
    unfold Shelf.each Shelf.cells
    rw [each_spec hf l, hf, hf, hf, hf]
    simp only [fam, List.mem_cons, exists_eq_or_imp]
    tauto

theorem shelf_near_spec (k x y : UInt64) (l : Shelf) (s : Cells) (Z : Finset (Fin 192)) :
    Z ∈ (l.near k x y s).fam ↔ Z ∈ s.fam ∨ ∃ Y ∈ l.cells.fam, Z = Y ∩ Two x y ∧ k.toNat ≤ Z.card :=
  each_spec (P := fun Y Z => Z = Y ∩ Two x y ∧ k.toNat ≤ Z.card) (put_spec k x y) l s Z

theorem shelve_spec (c : Cells) (s : Shelf) (Z : Finset (Fin 192)) :
    Z ∈ (shelve c s).cells.fam ↔ Z ∈ c.fam ∨ Z ∈ s.cells.fam := by
  fun_induction shelve c s with
  | case1 a b c d e f g h l s ih =>
    rw [ih]; simp only [Shelf.cells, fam, List.mem_cons]; tauto
  | case2 a b l s _ ih =>
    rw [ih]; simp only [Shelf.cells, fam, List.mem_cons]; tauto
  | case3 s => simp [fam]

theorem shelf_core (k : ℕ) (x y : UInt64) (l : Shelf) :
    Core k {Z | Z ∈ (l.near k.toUInt64 x y nil).fam} (l.cells.cutTo (Two x y)) := by
  refine ⟨fun Z hZ => ?_, ?_⟩
  · rcases (shelf_near_spec _ x y l nil Z).1 hZ with h | ⟨Y, hY, rfl, _⟩
    · simp [fam] at h
    · exact ⟨_, ⟨Y, hY, rfl⟩, Subset.rfl⟩
  · rintro _ ⟨Y, hY, rfl⟩ hc
    exact ⟨_, (shelf_near_spec _ x y l nil _).2 (Or.inr ⟨Y, hY, rfl, (toUInt64_le k).trans hc⟩), Subset.rfl⟩

/-- The trace of a mask. -/
def tr (x y : UInt64) (m : Mask) : Finset (Fin 192) := Two m.a m.b ∩ Two x y

theorem addTo_spec (x y : UInt64) : ∀ (ms : List Mask) (l : Cells) (Z : Finset (Fin 192)),
    Z ∈ (addTo x y ms l).fam ↔ Z ∈ l.fam ∨ ∃ m ∈ ms, Z = tr x y m
  | [], l, Z => by simp [addTo]
  | m :: ms, l, Z => by
    unfold addTo
    rw [addTo_spec x y ms]
    simp only [fam, List.mem_cons, exists_eq_or_imp, two_and, tr]
    tauto

theorem grow_spec (k budget : ℕ) (x y : UInt64) : ∀ (ms : List Mask) (l l' : Cells),
    grow k budget x y ms l = some l' → (∀ Z, Z ∈ l'.fam ↔ Z ∈ l.fam ∨ ∃ m ∈ ms, Z = tr x y m) ∧
      (Vanishes l.Kx (k + 1) → Vanishes l'.Kx (k + 1))
  | [], l, l', h => by
    simp only [grow, Option.some.injEq] at h
    subst h; simp
  | m :: ms, l, l', h => by
    unfold grow at h
    dsimp only at h
    split at h
    · simp at h
    rename_i hv
    obtain ⟨i1, i2⟩ := grow_spec k budget x y ms _ l' h
    refine ⟨fun Z => ?_, fun hl => i2 ?_⟩
    · rw [i1]
      simp only [fam, List.mem_cons, exists_eq_or_imp, two_and, tr]
      tauto
    · have h1 := ((tops_core k _).trans (near_core k (m.a &&& x) (m.b &&& y) l)).vanishes (acyc_sound _ _ _ _ hv)
      have h2 : l.cutTo (Two (m.a &&& x) (m.b &&& y)) =
          (Two (m.a &&& x) (m.b &&& y) ∩ ·) '' {Z | Z ∈ l.fam} :=
        Set.image_congr fun Z _ => inter_comm _ _
      rw [h2] at h1
      have h3 := vanishes_split hl h1
      have h4 : {Z | Z ∈ (cons (m.a &&& x) (m.b &&& y) l).fam} =
          insert (Two (m.a &&& x) (m.b &&& y)) {Z | Z ∈ l.fam} := by
        ext Z; simp [fam]
      unfold Kx
      rw [h4]; exact h3

end Cells

theorem closest_spec (s : List Mask) (Q : List Mask × Cells → Prop) : ∀ (old : List (List Mask × Cells))
    (b : List Mask × Cells), (∀ q ∈ old, Q q) → Q b → (∀ m ∈ b.1, m ∈ s) →
      Q (closest s old b) ∧ ∀ m ∈ (closest s old b).1, m ∈ s
  | [], b, _, h1, h2 => ⟨h1, h2⟩
  | (t, l) :: old, b, h, h1, h2 => by
    unfold closest
    have h3 : ∀ q ∈ old, Q q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    split_ifs with hc
    · refine closest_spec s Q old _ h3 (h _ List.mem_cons_self) ?_
      rw [Bool.and_eq_true] at hc
      exact fun m hm => List.contains_iff_mem.1 (List.all_eq_true.1 hc.2 m hm)
    · exact closest_spec s Q old _ h3 h1 h2

/-- A tested complex. -/
def Tested (k : ℕ) (x y : UInt64) (base : Cells) (q : List Mask × Cells) : Prop :=
  (∀ Z, Z ∈ q.2.fam ↔ Z ∈ base.fam ∨ ∃ m ∈ q.1, Z = Cells.tr x y m) ∧ Vanishes q.2.Kx k

theorem testAll_spec (k budget : ℕ) (x y : UInt64) (base : Cells) (hk : 0 < k) (hb : Vanishes base.Kx k) :
    ∀ (links : List (List Mask)) (old : List (List Mask × Cells)), (∀ q ∈ old, Tested k x y base q) →
      testAll k budget x y base links old = true → ∀ s ∈ links, ∃ l, Tested k x y base (s, l)
  | [], _, _, _, s, hs => by simp at hs
  | s :: r, old, hold, h, s', hs' => by
    unfold testAll at h
    obtain ⟨h1, h2⟩ := closest_spec s (Tested k x y base) old ([], base) hold ⟨by simp, hb⟩ (by simp)
    generalize closest s old ([], base) = q at h h1 h2
    obtain ⟨t, l⟩ := q
    dsimp only at h h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    split at h
    · rename_i l' hl'
      obtain ⟨g1, g2⟩ := Cells.grow_spec _ _ _ _ _ _ _ hl'
      have h3 : Tested (k + 1) x y base (s, l') := by
        refine ⟨fun Z => ?_, g2 h1.2⟩
        rw [g1, h1.1, or_assoc]
        refine or_congr_right ?_
        constructor
        · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
          · exact ⟨m, h2 m hm, e⟩
          · exact ⟨m, (List.mem_filter.1 hm).1, e⟩
        · rintro ⟨m, hm, e⟩
          by_cases h4 : m ∈ t
          · exact Or.inl ⟨m, h4, e⟩
          · exact Or.inr ⟨m, List.mem_filter.2 ⟨hm, by simpa using h4⟩, e⟩
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact ⟨l', h3⟩
      · refine testAll_spec (k + 1) budget x y base hk hb r _ (fun q hq => ?_) h s' hs'
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h3
        · exact hold q hq
    · split at h
      · exact absurd h (by decide)
      rename_i hv
      have h3 : Tested (k + 1) x y base (s, Cells.addTo x y s base) :=
        ⟨Cells.addTo_spec x y s base, (Cells.tops_core (k + 1) _).vanishes (Cells.acyc_sound _ _ _ _ hv)⟩
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact ⟨_, h3⟩
      · refine testAll_spec (k + 1) budget x y base hk hb r _ (fun q hq => ?_) h s' hs'
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h3
        · exact hold q hq

theorem linksOf_spec (ix : Std.HashMap Mask ℕ) (R : List Mask) : ∀ (ims : List (Mask × Turn))
    (l : List (List Mask)), (∀ s ∈ l, s ∈ linksOf ix R ims l) ∧
      ∀ q ∈ ims, (R.filter fun h => decide (ix.getD (q.2.act h) 0 < ix.getD q.1 0)) ∈ linksOf ix R ims l
  | [], l => ⟨fun _ h => h, by simp⟩
  | (n, g) :: r, l => by
    unfold linksOf
    dsimp only
    set s := R.filter fun h => decide (ix.getD (g.act h) 0 < ix.getD n 0) with hs
    obtain ⟨h1, h2⟩ := linksOf_spec ix R r (if l.contains s then l else s :: l)
    have h3 : ∀ s' ∈ l, s' ∈ (if l.contains s then l else s :: l) := fun s' h => by
      split_ifs
      · exact h
      · exact List.mem_cons_of_mem _ h
    refine ⟨fun s' h => h1 s' (h3 s' h), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · refine h1 s ?_
      split_ifs with h
      · exact List.contains_iff_mem.1 h
      · exact List.mem_cons_self
    · exact h2 q hq

/-! ### Adding an orbit -/

/-- Add an orbit to a family without homology, one set after the other. The link of each set is
moved back to `u`. -/
theorem wall_add {W : Set (Finset (Fin 192))} {S : Set (Equiv.Perm (Fin 192))} {k : ℕ}
    (hW : ∀ γ ∈ S, ∀ Z ∈ W, img γ Z ∈ W) (hv : Vanishes (Gen W) (k + 1)) {u : Finset (Fin 192)}
    {L : List Mask} (hL : ∀ γ ∈ S, ∀ m ∈ L, ∃ n ∈ L, n.toSet = img γ m.toSet) (rk : Mask → ℕ)
    (hp : L.Pairwise fun a b => rk b < rk a)
    (ht : ∀ n ∈ L, ∃ γ ∈ Subgroup.closure S, n.toSet = img γ u ∧ ∃ act : Mask → Mask,
      (∀ h ∈ L, (act h).toSet = img γ h.toSet) ∧
      Vanishes (Gen ({Z | ∃ Y ∈ W, Z = Y ∩ u} ∪ {Z | ∃ h ∈ L, rk (act h) < rk n ∧ Z = h.toSet ∩ u})) k) :
    ∀ r, r <:+ L → Vanishes (Gen (W ∪ {Z | ∃ m ∈ r, Z = m.toSet})) (k + 1) := by
  have cW : ∀ γ ∈ Subgroup.closure S, ∀ Z ∈ W, img γ Z ∈ W := fun γ hγ Z hZ =>
    closed_of_gens hW ⟨γ, hγ, rfl⟩ hZ
  have cL : ∀ γ ∈ Subgroup.closure S, ∀ m ∈ L, ∃ n ∈ L, n.toSet = img γ m.toSet := by
    intro γ hγ m hm
    have := closed_of_gens (S := S) (H := {Z | ∃ n ∈ L, n.toSet = Z}) (fun δ hδ Z ⟨n, hn, e⟩ => by
      obtain ⟨n', h1, h2⟩ := hL δ hδ n hn
      exact ⟨n', h1, by rw [h2, e]⟩) ⟨γ, hγ, rfl⟩ (show m.toSet ∈ _ from ⟨m, hm, rfl⟩)
    exact this
  intro r
  induction r with
  | nil =>
    intro _
    have : {Z : Finset (Fin 192) | ∃ m ∈ ([] : List Mask), Z = m.toSet} = ∅ := by ext Z; simp
    rw [this, Set.union_empty]; exact hv
  | cons n r ih =>
    intro hr
    obtain ⟨pre, hpre⟩ := hr
    have ih := ih ⟨pre ++ [n], by rw [← hpre]; simp⟩
    have hn : n ∈ L := by rw [← hpre]; simp
    have hrL : ∀ m ∈ r, m ∈ L := fun m hm => by rw [← hpre]; simp [hm]
    -- the sets after `n` are those with a smaller number
    have hlt : ∀ m ∈ L, m ∈ r ↔ rk m < rk n := by
      rw [← hpre, List.pairwise_append, List.pairwise_cons] at hp
      obtain ⟨_, ⟨h1, _⟩, h2⟩ := hp
      intro m hm
      refine ⟨h1 m, fun h => ?_⟩
      rw [← hpre] at hm
      rcases List.mem_append.1 hm with hm | hm
      · have := h2 m hm n List.mem_cons_self; omega
      · rcases List.mem_cons.1 hm with rfl | hm
        · omega
        · exact hm
    obtain ⟨γ, hγ, hnu, act, hact, hvan⟩ := ht n hn
    have himg : ∀ A : Finset (Fin 192), A.image γ = img γ A := fun A => by
      ext j
      rw [mem_img, mem_image]
      exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, Equiv.symm_apply_apply]; exact ha,
        fun h => ⟨_, h, Equiv.apply_symm_apply _ _⟩⟩
    have h1 := vanishes_image (P := u) (f := γ) (γ.injective.injOn) (by
      rintro A (⟨Y, _, rfl⟩ | ⟨h, _, _, rfl⟩) <;> exact inter_subset_right) hvan
    have h2 : ((·.image γ) '' ({Z | ∃ Y ∈ W, Z = Y ∩ u} ∪
        {Z | ∃ h ∈ L, rk (act h) < rk n ∧ Z = h.toSet ∩ u})) =
        (n.toSet ∩ ·) '' (W ∪ {Z | ∃ m ∈ r, Z = m.toSet}) := by
      ext Z
      constructor
      · rintro ⟨_, ⟨Y, hY, rfl⟩ | ⟨h, hh, hr, rfl⟩, rfl⟩
        · refine ⟨img γ Y, Or.inl (cW γ hγ Y hY), ?_⟩
          show n.toSet ∩ img γ Y = (Y ∩ u).image γ
          rw [himg, img_inter, hnu, inter_comm]
        · obtain ⟨m, hm, e⟩ := cL γ hγ h hh
          have e' : act h = m := toSet_inj (by rw [hact h hh, e])
          rw [e'] at hr
          refine ⟨m.toSet, Or.inr ⟨m, (hlt m hm).2 hr, rfl⟩, ?_⟩
          show n.toSet ∩ m.toSet = (h.toSet ∩ u).image γ
          rw [himg, img_inter, hnu, e, inter_comm]
      · rintro ⟨_, hY | ⟨m, hm, rfl⟩, rfl⟩
        · rename_i Y
          refine ⟨_, Or.inl ⟨img γ⁻¹ Y, cW _ (inv_mem hγ) Y hY, rfl⟩, ?_⟩
          show (img γ⁻¹ Y ∩ u).image γ = n.toSet ∩ Y
          rw [himg, img_inter, ← hnu, ← img_mul, mul_inv_cancel, img_one, inter_comm]
        · obtain ⟨h, hh, e⟩ := cL _ (inv_mem hγ) m (hrL m hm)
          have e1 : img γ h.toSet = m.toSet := by rw [e, ← img_mul, mul_inv_cancel, img_one]
          have e' : act h = m := toSet_inj (by rw [hact h hh, e1])
          refine ⟨_, Or.inr ⟨h, hh, by rw [e']; exact (hlt m (hrL m hm)).1 hm, rfl⟩, ?_⟩
          show (h.toSet ∩ u).image γ = n.toSet ∩ m.toSet
          rw [himg, img_inter, ← hnu, e1, inter_comm]
    rw [h2] at h1
    have h3 := vanishes_split ih h1
    have h4 : W ∪ {Z | ∃ m ∈ n :: r, Z = m.toSet} = insert n.toSet (W ∪ {Z | ∃ m ∈ r, Z = m.toSet}) := by
      ext Z
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_insert_iff]
      tauto
    rw [h4]; exact h3

/-! ### Groups of row permutations -/

theorem places_spec {g : Sym} {γ : Equiv.Perm (Fin 192)} (h : Rep g γ) (p : Fin 192) :
    (places g).getD p.val 192 = (γ p).val := by
  unfold places
  rw [getD_lt _ _ (by rw [Array.size_ofFn]; exact p.isLt), Array.getElem_ofFn]
  have h1 : ((⟨0, 0, 0⟩ : Mask).set p.val).toSet = {p} := by
    ext u
    rw [mem_toSet, has_set _ _ _ p.isLt u.isLt, has_empty, Bool.false_or, decide_eq_true_iff,
      mem_singleton, Fin.ext_iff]
  have h2 : ∀ q, q ∈ bits 192 (g.act ((⟨0, 0, 0⟩ : Mask).set p.val)) ↔ q = (γ p).val := by
    intro q
    rw [mem_bits]
    constructor
    · rintro ⟨hq, h3⟩
      have h4 : (⟨q, hq⟩ : Fin 192) ∈ (g.act ((⟨0, 0, 0⟩ : Mask).set p.val)).toSet := mem_toSet.2 h3
      rw [h, h1, mem_img, mem_singleton] at h4
      rw [← h4, Equiv.apply_symm_apply]
    · rintro rfl
      refine ⟨(γ p).isLt, ?_⟩
      have h4 : γ p ∈ (g.act ((⟨0, 0, 0⟩ : Mask).set p.val)).toSet := by
        rw [h, h1, mem_img, mem_singleton, Equiv.symm_apply_apply]
      exact mem_toSet.1 h4
  generalize bits 192 (g.act ((⟨0, 0, 0⟩ : Mask).set p.val)) = l at h2
  cases l with
  | nil => exact absurd ((h2 _).2 rfl) (by simp)
  | cons a l => exact (h2 a).1 List.mem_cons_self

theorem isGroup_spec {n : ℕ} {w : Mask} {G : List Sym} (hw : ∀ p < 192, w.has p = true → p < n)
    (hG : ∀ g ∈ G, ∃ γ, Rep g γ ∧ g.act w = w) (h : isGroup (bits n w) G = true) {γ δ : Equiv.Perm (Fin 192)} (hγ : γ ∈ gens G) (hδ : δ ∈ gens G) :
    ∃ ε ∈ gens G, ∀ Z ⊆ w.toSet, img ε Z = img γ (img δ Z) := by
  obtain ⟨g, hg, h1⟩ := hγ
  obtain ⟨g', hg', h2⟩ := hδ
  unfold isGroup at h
  dsimp only at h
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h _ (List.mem_map_of_mem hg)) _
    (List.mem_map_of_mem (List.mem_map_of_mem hg'))
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at h3
  obtain ⟨t, ht, h4⟩ := List.mem_map.1 h3
  obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 ht
  obtain ⟨ε, h5, _⟩ := hG g'' hg''
  refine ⟨ε, ⟨g'', hg'', h5⟩, fun Z hZ => ?_⟩
  have h6 : ∀ p ∈ w.toSet, ε p = γ (δ p) := by
    intro p hp
    have hp' : p.val ∈ bits n w := mem_bits.2 ⟨hw _ p.isLt (mem_toSet.1 hp), mem_toSet.1 hp⟩
    rw [List.map_map] at h4
    have h7 := List.map_inj_left.1 h4 _ hp'
    simp only [Function.comp_apply] at h7
    rw [places_spec h5, places_spec h2, places_spec h1] at h7
    exact Fin.ext h7
  ext j
  simp only [mem_img]
  constructor
  · intro h7
    have h8 := h6 _ (hZ h7)
    rw [Equiv.apply_symm_apply] at h8
    rw [h8, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h7
  · intro h7
    have h8 := h6 _ (hZ h7)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h8
    rw [← h8, Equiv.symm_apply_apply]; exact h7

theorem imagesOf_spec (z : Mask) : ∀ (T : List Turn) (t : Std.HashMap Mask ℕ) (l : List (Mask × Turn)),
    (∀ q ∈ (imagesOf z T t l).2, q ∈ l ∨ ∃ g ∈ T, q = (g.act z, g)) ∧
    (∀ q ∈ l, q ∈ (imagesOf z T t l).2) ∧
    ((∀ m, t.contains m = true → ∃ q ∈ l, q.1 = m) → ∀ g ∈ T, ∃ q ∈ (imagesOf z T t l).2, q.1 = g.act z)
  | [], t, l => ⟨fun q h => Or.inl h, fun q h => h, by simp⟩
  | g :: T, t, l => by
    unfold imagesOf
    dsimp only
    split_ifs with hc
    · obtain ⟨h1, h2, h3⟩ := imagesOf_spec z T t l
      refine ⟨fun q hq => (h1 q hq).imp_right fun ⟨g', hg, e⟩ => ⟨g', List.mem_cons_of_mem _ hg, e⟩, h2,
        fun ht g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · obtain ⟨q, hq, e⟩ := ht _ hc
        exact ⟨q, h2 q hq, e⟩
      · exact h3 ht g' hg'
    · obtain ⟨h1, h2, h3⟩ := imagesOf_spec z T (t.insert (g.act z) (t.size + 1)) ((g.act z, g) :: l)
      refine ⟨fun q hq => ?_, fun q hq => h2 q (List.mem_cons_of_mem _ hq), fun ht g' hg' => ?_⟩
      · rcases h1 q hq with h | ⟨g', hg, e⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg, e⟩
      · rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨_, h2 _ List.mem_cons_self, rfl⟩
        · refine h3 (fun m hm => ?_) g' hg'
          rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at hm
          rcases hm with rfl | hm
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · obtain ⟨q, hq, e⟩ := ht m hm
            exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem falling_spec (ix : Std.HashMap Mask ℕ) : ∀ (l : List (Mask × Turn)) (b : ℕ), falling ix l b = true →
    (∀ q ∈ l, ix.getD q.1 0 < b) ∧ (l.map (·.1)).Pairwise fun a b => ix.getD b 0 < ix.getD a 0
  | [], b, _ => by simp
  | (n, g) :: l, b, h => by
    unfold falling at h
    dsimp only at h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := falling_spec ix l _ h.2
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h.1
      · exact (h1 q hq).trans h.1
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun m hm => ?_, h2⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact h1 q hq

theorem addAll_spec : ∀ (l : List (Mask × Turn)) (c : Cells) (Z : Finset (Fin 192)),
    Z ∈ (Cells.addAll l c).fam ↔ Z ∈ c.fam ∨ ∃ q ∈ l, Z = Two q.1.a q.1.b
  | [], c, Z => by simp [Cells.addAll]
  | (m, g) :: l, c, Z => by
    unfold Cells.addAll
    rw [addAll_spec l]
    simp only [Cells.fam, List.mem_cons, exists_eq_or_imp]
    tauto

/-! ### The test of one ray -/

/-- What is known about the wall. -/
structure Wall (G : List Sym) (w : Mask) (k : ℕ) (l : Cells) : Prop where
  sub : ∀ Z ∈ l.fam, Z ⊆ w.toSet
  closed : ∀ γ ∈ gens G, ∀ Z ∈ l.fam, img γ Z ∈ l.fam
  vanishes : Vanishes l.Kx k

theorem two_of (m : Mask) (h : ∀ p ∈ m.toSet, p.val < 128) : Two m.a m.b = m.toSet := by
  ext v; rw [two_mask]; exact ⟨And.right, fun h' => ⟨h v h', h'⟩⟩

theorem near_core' {k : ℕ} (u : Finset (Fin 192)) (x y : UInt64) (hu : Two x y = u) (l : Shelf) :
    Core k {Z | Z ∈ ((l.near k.toUInt64 x y .nil).tops k.toUInt64).fam} {Z | ∃ Y ∈ l.cells.fam, Z = Y ∩ u} := by
  have h := (Cells.tops_core k _).trans (Cells.shelf_core k x y l)
  have e : l.cells.cutTo (Two x y) = {Z | ∃ Y ∈ l.cells.fam, Z = Y ∩ u} := by
    rw [hu]; ext Z
    constructor
    · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, rfl⟩
    · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, rfl⟩
  rwa [e] at h

theorem test_spec {e : Plan} {G : List Sym} {w : Mask} {k : ℕ} (hd : e.d = k + 4)
    (hT : e.turns = G.map Turn.make) (h128 : ∀ p ∈ w.toSet, p.val < 128)
    (hG : ∀ g ∈ G, ∃ γ, Rep g γ ∧ g.act w = w)
    (hgr : ∀ γ ∈ gens G, ∀ δ ∈ gens G, ∃ ε ∈ gens G, ∀ Z ⊆ w.toSet, img ε Z = img γ (img δ Z))
    {wall : Shelf} (hW : Wall G w (k + 2) wall.cells) {z : Mask} (hz : z.toSet ⊆ w.toSet)
    (h : e.test wall z (imagesOf z e.turns {} []).1 (imagesOf z e.turns {} []).2 = true) :
    Wall G w (k + 2) (((Cells.addAll (imagesOf z e.turns {} []).2 .nil).shelve wall).cells) ∧
      Two z.a z.b ∈ (((Cells.addAll (imagesOf z e.turns {} []).2 .nil).shelve wall).cells).fam ∧
      ∀ Z ∈ (((Cells.addAll (imagesOf z e.turns {} []).2 .nil).shelve wall).cells).fam, Z ∈ wall.cells.fam ∨ Sim (gens G) z.toSet Z := by
  obtain ⟨i1, -, i3⟩ := imagesOf_spec z e.turns {} []
  have i3 := i3 (fun m hm => by simp at hm)
  generalize (imagesOf z e.turns {} []).1 = ix at h
  generalize (imagesOf z e.turns {} []).2 = ims at h i1 i3
  have hfix : ∀ γ ∈ gens G, img γ w.toSet = w.toSet := by
    rintro γ ⟨g, hg, h1⟩
    obtain ⟨_, _, h2⟩ := hG g hg
    rw [← h1, h2]
  have himg : ∀ γ ∈ gens G, ∀ Z ⊆ w.toSet, img γ Z ⊆ w.toSet := fun γ hγ Z hZ => by
    rw [← hfix γ hγ]; exact map_subset_map.2 hZ
  have hact : ∀ g ∈ G, ∀ γ, Rep g γ → ∀ m : Mask, m.toSet ⊆ w.toSet → ((Turn.make g).act m).toSet = img γ m.toSet :=
    fun g hg γ h1 m hm => turn_act h1 (fun p hp => h128 p (hm hp)) fun p hp => h128 p (himg γ ⟨g, hg, h1⟩ _ hm hp)
  -- the images
  have j1 : ∀ q ∈ ims, ∃ g ∈ G, ∃ γ ∈ gens G, Rep g γ ∧ q.2 = Turn.make g ∧ q.1.toSet = img γ z.toSet := by
    intro q hq
    rcases i1 q hq with h1 | ⟨t, ht, rfl⟩
    · simp at h1
    rw [hT] at ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ht
    obtain ⟨γ, h1, _⟩ := hG g hg
    exact ⟨g, hg, γ, ⟨g, hg, h1⟩, h1, rfl, hact g hg γ h1 z hz⟩
  have j2 : ∀ γ ∈ gens G, ∃ q ∈ ims, q.1.toSet = img γ z.toSet := by
    rintro γ ⟨g, hg, h1⟩
    obtain ⟨q, hq, e1⟩ := i3 (Turn.make g) (by rw [hT]; exact List.mem_map_of_mem hg)
    exact ⟨q, hq, by rw [e1, hact g hg γ h1 z hz]⟩
  have jw : ∀ q ∈ ims, q.1.toSet ⊆ w.toSet := fun q hq => by
    obtain ⟨_, _, γ, hγ, _, _, e1⟩ := j1 q hq
    rw [e1]; exact himg γ hγ _ hz
  have jt : ∀ q ∈ ims, Two q.1.a q.1.b = q.1.toSet := fun q hq => two_of _ fun p hp => h128 p (jw q hq hp)
  -- the test
  unfold Plan.test at h
  dsimp only at h
  rw [show e.d - 3 = k + 1 by omega] at h
  split at h
  · exact absurd h (by decide)
  rename_i hbase
  set base := (wall.near (k + 1).toUInt64 z.a z.b .nil).tops (k + 1).toUInt64 with hb
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hzt : Two z.a z.b = z.toSet := two_of _ fun p hp => h128 p (hz hp)
  have hcore := near_core' (k := k + 1) z.toSet z.a z.b hzt wall
  rw [← hb] at hcore
  have hbv : Vanishes base.Kx (k + 1) := Cells.acyc_sound _ _ _ _ hbase
  obtain ⟨-, hfall⟩ := falling_spec ix ims _ h1
  set RR := (ims.map (·.1)).filter fun h =>
    decide (k + 1 ≤ (pop64 (h.a &&& z.a) + pop64 (h.b &&& z.b)).toNat) && !base.covers (h.a &&& z.a) (h.b &&& z.b) with hRR
  have htest := testAll_spec (k + 1) e.L.budget z.a z.b base (Nat.succ_pos _) hbv _ _ (by
    intro q hq
    rw [List.mem_singleton.1 hq]
    exact ⟨by simp, hbv⟩) h3
  have hzmem : ∃ q ∈ ims, q.1 = z := by
    obtain ⟨q, hq, e1⟩ := List.any_eq_true.1 h2
    exact ⟨q, hq, eq_of_beq e1⟩
  have hadd := wall_add (W := {Z | Z ∈ wall.cells.fam}) (S := gens G) (k := k + 1) (u := z.toSet) (L := ims.map (·.1))
    hW.closed hW.vanishes (by
      intro γ hγ m hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, _, δ, hδ, _, _, e1⟩ := j1 q hq
      obtain ⟨ε, hε, e2⟩ := hgr γ hγ δ hδ
      obtain ⟨q', hq', e3⟩ := j2 ε hε
      exact ⟨q'.1, List.mem_map_of_mem hq', by rw [e3, e2 _ hz, e1]⟩) (fun m => ix.getD m 0) hfall (by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
      obtain ⟨g, hg, γ, hγ, hrep, e1, e2⟩ := j1 q hq
      refine ⟨γ, Subgroup.subset_closure hγ, e2, q.2.act, fun m hm => ?_, ?_⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hm
        rw [e1]; exact hact g hg γ hrep _ (jw q' hq')
      obtain ⟨l, hl1, hl2⟩ := htest _ (List.mem_mergeSort.2 ((linksOf_spec ix RR ims []).2 q hq))
      have hs : ∀ m, m ∈ RR.filter (fun h => decide (ix.getD (q.2.act h) 0 < ix.getD q.1 0)) → m ∈ ims.map (·.1) :=
        fun m hm => (List.mem_filter.1 (List.mem_filter.1 hm).1).1
      have htr : ∀ m ∈ ims.map (·.1), Cells.tr z.a z.b m = m.toSet ∩ z.toSet := by
        intro m hm
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hm
        rw [Cells.tr, hzt, jt q' hq']
      refine Core.vanishes (A := {Z | Z ∈ l.fam}) ⟨fun Z hZ => ?_, fun Z hZ hc => ?_⟩ hl2
      · rcases (hl1 Z).1 hZ with hZ | ⟨m, hm, rfl⟩
        · obtain ⟨Y, hY, h4⟩ := hcore.sub Z hZ
          exact ⟨Y, Or.inl hY, h4⟩
        · refine ⟨_, Or.inr ⟨m, hs m hm, of_decide_eq_true (List.mem_filter.1 hm).2, rfl⟩, ?_⟩
          rw [htr m (hs m hm)]
      · rcases hZ with hZ | ⟨m, hm, hr, rfl⟩
        · obtain ⟨Y, hY, h4⟩ := hcore.sup Z hZ hc
          exact ⟨Y, (hl1 Y).2 (Or.inl hY), h4⟩
        · by_cases h4 : m ∈ RR
          · exact ⟨_, (hl1 _).2 (Or.inr ⟨m, List.mem_filter.2 ⟨h4, decide_eq_true hr⟩, rfl⟩), (htr m hm).ge⟩
          · rw [hRR, List.mem_filter, not_and] at h4
            have h4 := h4 hm
            have e3 : Two (m.a &&& z.a) (m.b &&& z.b) = m.toSet ∩ z.toSet := by
              rw [two_and]; exact htr m hm
            rw [Bool.and_eq_true, not_and_or, decide_eq_true_iff, two_card, e3] at h4
            have h5 : base.covers (m.a &&& z.a) (m.b &&& z.b) = true := by
              rcases h4 with h4 | h4
              · exact absurd hc h4
              · simpa using h4
            obtain ⟨Y, hY, h6⟩ := Cells.covers_spec h5
            exact ⟨Y, (hl1 Y).2 (Or.inl hY), by rw [← e3]; exact h6⟩) _ List.suffix_rfl
  have hfam : {Z | Z ∈ ((Cells.addAll ims .nil).shelve wall).cells.fam} =
      {Z | Z ∈ wall.cells.fam} ∪ {Z | ∃ m ∈ ims.map (·.1), Z = m.toSet} := by
    ext Z
    show Z ∈ ((Cells.addAll ims .nil).shelve wall).cells.fam ↔ Z ∈ wall.cells.fam ∨ ∃ m ∈ ims.map (·.1), Z = m.toSet
    rw [Cells.shelve_spec, addAll_spec, or_comm, or_iff_right (a := Z ∈ Cells.nil.fam) (by simp [Cells.fam])]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, List.mem_map_of_mem hq, jt q hq⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact ⟨q, hq, (jt q hq).symm⟩
  have hiff := fun Z => Set.ext_iff.1 hfam Z
  refine ⟨⟨fun Z hZ => ?_, fun γ hγ Z hZ => ?_, by unfold Cells.Kx; rw [hfam]; exact hadd⟩, ?_, fun Z hZ => ?_⟩
  · rcases (hiff Z).1 hZ with h4 | ⟨m, hm, rfl⟩
    · exact hW.sub Z h4
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact jw q hq
  · refine (hiff _).2 ?_
    rcases (hiff Z).1 hZ with h4 | ⟨m, hm, rfl⟩
    · exact Or.inl (hW.closed γ hγ Z h4)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, _, δ, hδ, _, _, e1⟩ := j1 q hq
      obtain ⟨ε, hε, e2⟩ := hgr γ hγ δ hδ
      obtain ⟨q', hq', e3⟩ := j2 ε hε
      exact Or.inr ⟨q'.1, List.mem_map_of_mem hq', by rw [e3, e2 _ hz, e1]⟩
  · obtain ⟨q, hq, rfl⟩ := hzmem
    exact (hiff _).2 (Or.inr ⟨_, List.mem_map_of_mem hq, hzt⟩)
  · rcases (hiff Z).1 hZ with h4 | ⟨m, hm, rfl⟩
    · exact Or.inl h4
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, _, δ, hδ, _, _, e1⟩ := j1 q hq
      right; rw [e1]; exact Sim.of_mem hδ _

end NineSites.Topo
