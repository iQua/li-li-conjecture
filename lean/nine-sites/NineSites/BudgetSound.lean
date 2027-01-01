import NineSites.TopoSound
import NineSites.Traverse
import NineSites.EnumSound

set_option autoImplicit false

/-! # Soundness of the homology test with a budget, and of row permutations -/
namespace NineSites.Topo
open Finset NineSites.Sep

theorem proveIn_sound : ∀ (fuel : ℕ) (l : List Mask) (k w : ℕ), proveIn fuel l k w ≠ 0 →
    Vanishes (Cx l) k := by
  intro fuel
  induction fuel with
  | zero => intro l k w h; simp [proveIn] at h
  | succ fuel ih =>
    intro l k w h
    rw [proveIn] at h
    by_cases h1 : k = 0
    · rw [ite_eq_left h1] at h; exact absurd rfl h
    rw [ite_eq_right h1] at h
    by_cases h2 : l.length ≤ k
    · exact vanishes_few k _ (Nat.pos_of_ne_zero h1) (by simpa using h2)
    rw [ite_eq_right h2] at h
    dsimp only at h
    split at h
    · exact absurd rfl h
    refine vanishes_reduce ?_
    generalize dedupe k (order l) [] = fs at h ⊢
    generalize w - _ = w at h
    by_cases h3 : fs.length ≤ k
    · exact vanishes_few k _ (Nat.pos_of_ne_zero h1) (by simpa using h3)
    rw [ite_eq_right h3] at h
    by_cases h4 : ((meetAll fs (~~~0) (~~~0) (~~~0)).a != 0 ||
        (meetAll fs (~~~0) (~~~0) (~~~0)).b != 0 ||
        (meetAll fs (~~~0) (~~~0) (~~~0)).c != 0) = true
    · obtain ⟨v, hv⟩ := exists_mem h4
      exact vanishes_core fun m hm => (meetAll_eq fs _ _ _ m hm).1 hv
    rw [ite_eq_right h4] at h
    generalize scan fs _ _ _ = s at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
    by_cases h5 : (decide (s.occ + 1 ≤ k + 1) && occLe fs (k + 1 - 1) 192) = true
    · rw [Bool.and_eq_true] at h5
      refine vanishes_occ k _ fun v => ?_
      have := occLe_spec 192 h5.2 v.val v.isLt
      rw [countRow_eq, zero_add] at this
      simpa using this
    rw [ite_eq_right h5] at h
    split at h
    · by_cases h6 : 192 ≤ s.rare
      · rw [ite_eq_left h6] at h; exact absurd rfl h
      rw [ite_eq_right h6] at h
      split at h
      · exact absurd rfl h
      · rename_i h7
        exact vanishes_split_row (not_le.1 h6) (ih _ _ _ h7) (ih _ _ _ h)
    · split at h
      · rename_i keep hkeep
        have h6 := dropAll_sound _ _ _ hkeep (ih _ _ _ h)
        have : ∀ m : Mask, (m.inter full).toSet = m.toSet := fun m => by
          rw [toSet_inter, toSet_full, inter_univ]
        unfold Cx at h6 ⊢
        simpa only [List.map_map, Function.comp_def, this] using h6
      · exact absurd rfl h

/-! ### Masks as sets -/

theorem has_join (m n : Mask) (v : ℕ) : (m.join n).has v = (m.has v || n.has v) := by
  rw [has_eq, has_eq, has_eq]
  simp only [Mask.join, Mask.word]
  split_ifs <;> rw [testBit_or]

theorem toSet_join (m n : Mask) : (m.join n).toSet = m.toSet ∪ n.toSet := by
  ext v; rw [mem_union, mem_toSet, mem_toSet, mem_toSet, has_join, Bool.or_eq_true]

theorem toSet_empty : (⟨0, 0, 0⟩ : Mask).toSet = ∅ := by
  ext v
  rw [mem_toSet, has_eq]
  have : (⟨0, 0, 0⟩ : Mask).word v.val = 0 := by unfold Mask.word; split_ifs <;> rfl
  rw [this]; simp

theorem toSet_inj {m n : Mask} (h : m.toSet = n.toSet) : m = n := mask_ext fun v hv => by
  have := Finset.ext_iff.1 h ⟨v, hv⟩
  rw [mem_toSet, mem_toSet] at this
  exact Bool.eq_iff_iff.2 this

instance : LawfulBEq Mask where
  eq_of_beq {m n} h := by
    by_contra hne
    have : (m == n) = false := by
      cases m; cases n
      simp only [Mask.mk.injEq, not_and_or] at hne
      have h1 := h
      change ((_ == _) && ((_ == _) && (_ == _))) = true at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      tauto
    rw [h] at this; exact absurd this (by decide)
  rfl {m} := by cases m; show ((_ == _) && ((_ == _) && (_ == _))) = true; simp

/-! ### Permutations -/

theorem has_byteImage (tab : Array ℕ) (i b : ℕ) (ht : ∀ p < 192, tab.getD p p < 192) (hi : i < 24)
    {q : ℕ} (hq : q < 192) : ∀ n ≤ 8, (byteImage tab i b n).has q = true ↔
      ∃ j < n, b.testBit j = true ∧ tab.getD (8 * i + j) (8 * i + j) = q
  | 0, _ => by
    have : (byteImage tab i b 0).has q = false := by
      have := mem_toSet (m := ⟨0, 0, 0⟩) (v := ⟨q, hq⟩)
      rw [toSet_empty] at this
      exact Bool.eq_false_iff.2 fun h => absurd (this.2 h) (Finset.notMem_empty _)
    rw [this]; simp
  | n + 1, hn => by
    have ih := has_byteImage tab i b ht hi hq n (by omega)
    unfold byteImage
    simp only
    by_cases hb : b.testBit n = true
    · rw [ite_eq_left hb, has_set _ _ _ (ht _ (by omega)) hq, Bool.or_eq_true, ih,
        decide_eq_true_iff]
      constructor
      · rintro (⟨j, h1, h2⟩ | h)
        · exact ⟨j, by omega, h2⟩
        · exact ⟨n, by omega, hb, h.symm⟩
      · rintro ⟨j, h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
        · exact Or.inl ⟨j, h1, h2, h3⟩
        · exact Or.inr h3.symm
    · rw [ite_eq_right hb, ih]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by omega, h2⟩
      · rintro ⟨j, h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
        · exact ⟨j, h1, h2, h3⟩
        · exact absurd h2 hb

theorem has_at (tab : Array ℕ) (ht : ∀ p < 192, tab.getD p p < 192) {i k : ℕ} (hi : i < 24)
    (hk : k < 8) (w : UInt64) {q : ℕ} (hq : q < 192) :
    ((Sym.make tab).at i w (8 * k).toUInt64).has q = true ↔
      ∃ j < 8, w.toNat.testBit (8 * k + j) = true ∧ tab.getD (8 * i + j) (8 * i + j) = q := by
  have h1 : ((8 * k).toUInt64).toNat = 8 * k := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h2 : ((w >>> (8 * k).toUInt64) &&& 255).toNat = (w.toNat >>> (8 * k)) % 2 ^ 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have h3 : (w.toNat >>> (8 * k)) % 2 ^ 8 < 256 := Nat.mod_lt _ (by norm_num)
  have h4 : (Sym.make tab).at i w (8 * k).toUInt64 =
      byteImage tab i ((w.toNat >>> (8 * k)) % 2 ^ 8) 8 := by
    unfold Sym.at Sym.make
    simp only
    rw [h2]
    generalize (w.toNat >>> (8 * k)) % 2 ^ 8 = n at h3 ⊢
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
    show byteImage tab ((256 * i + n) / 256) ((256 * i + n) % 256) 8 = _
    rw [show (256 * i + n) / 256 = i by omega, show (256 * i + n) % 256 = n by omega]
  rw [h4, has_byteImage tab i _ ht hi hq 8 le_rfl]
  refine exists_congr fun j => and_congr_right fun hj => and_congr_left fun _ => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

theorem eight (P : ℕ → Prop) : (((P 0 ∨ P 1) ∨ P 2 ∨ P 3) ∨ (P 4 ∨ P 5) ∨ P 6 ∨ P 7) ↔
    ∃ k < 8, P k := by
  constructor
  · rintro (((h | h) | h | h) | (h | h) | h | h)
    exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩, ⟨3, by norm_num, h⟩,
      ⟨4, by norm_num, h⟩, ⟨5, by norm_num, h⟩, ⟨6, by norm_num, h⟩, ⟨7, by norm_num, h⟩]
  · rintro ⟨k, hk, h⟩
    interval_cases k
    exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr (Or.inl h)),
      Or.inl (Or.inr (Or.inr h)), Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inl (Or.inr h)),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

theorem has_word (tab : Array ℕ) (ht : ∀ p < 192, tab.getD p p < 192) {i : ℕ} (hi : i + 8 ≤ 24)
    (w : UInt64) {q : ℕ} (hq : q < 192) : ((Sym.make tab).word i w).has q = true ↔
      ∃ j < 64, w.toNat.testBit j = true ∧ tab.getD (8 * i + j) (8 * i + j) = q := by
  unfold Sym.word
  by_cases hw : (w == 0) = true
  · rw [ite_eq_left hw]
    have hw : w = 0 := by simpa using hw
    have h0 := mem_toSet (m := ⟨0, 0, 0⟩) (v := ⟨q, hq⟩)
    rw [toSet_empty] at h0
    subst hw
    constructor
    · intro h; exact absurd (h0.2 h) (Finset.notMem_empty _)
    · rintro ⟨j, _, h, _⟩; simp at h
  rw [ite_eq_right hw]
  simp only [has_join, Bool.or_eq_true]
  refine (eight fun k => ((Sym.make tab).at (i + k) w (8 * k).toUInt64).has q = true).trans ?_
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨j, hj, h1, h2⟩ := (has_at tab ht (by omega) hk w hq).1 h
    refine ⟨8 * k + j, by omega, h1, ?_⟩
    rw [show 8 * i + (8 * k + j) = 8 * (i + k) + j by ring]; exact h2
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j / 8, by omega, (has_at tab ht (by omega) (by omega) w hq).2
      ⟨j % 8, Nat.mod_lt _ (by norm_num), ?_, ?_⟩⟩
    · rw [show 8 * (j / 8) + j % 8 = j by omega]; exact h1
    · rw [show 8 * (i + j / 8) + j % 8 = 8 * i + j by omega]; exact h2

theorem has_act (tab : Array ℕ) (ht : ∀ p < 192, tab.getD p p < 192) (m : Mask) {q : ℕ}
    (hq : q < 192) : ((Sym.make tab).act m).has q = true ↔
      ∃ p < 192, m.has p = true ∧ tab.getD p p = q := by
  unfold Sym.act
  rw [has_join, has_join, Bool.or_eq_true, Bool.or_eq_true, has_word tab ht (by norm_num) _ hq,
    has_word tab ht (by norm_num) _ hq, has_word tab ht (by norm_num) _ hq]
  constructor
  · rintro ((⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩) | ⟨j, hj, h1, h2⟩)
    · refine ⟨8 * 0 + j, by omega, ?_, h2⟩
      rw [has_eq, Mask.word, ite_eq_left (by omega), show (8 * 0 + j) % 64 = j by omega]; exact h1
    · refine ⟨8 * 8 + j, by omega, ?_, h2⟩
      rw [has_eq, Mask.word, ite_eq_right (by omega), ite_eq_left (by omega),
        show (8 * 8 + j) % 64 = j by omega]; exact h1
    · refine ⟨8 * 16 + j, by omega, ?_, h2⟩
      rw [has_eq, Mask.word, ite_eq_right (by omega), ite_eq_right (by omega),
        show (8 * 16 + j) % 64 = j by omega]; exact h1
  · rintro ⟨p, hp, h1, h2⟩
    rw [has_eq, Mask.word] at h1
    by_cases c1 : p < 64
    · rw [ite_eq_left c1, Nat.mod_eq_of_lt c1] at h1
      exact Or.inl (Or.inl ⟨p, c1, h1, by rw [show 8 * 0 + p = p by omega]; exact h2⟩)
    · rw [ite_eq_right c1] at h1
      by_cases c2 : p < 128
      · rw [ite_eq_left c2] at h1
        refine Or.inl (Or.inr ⟨p % 64, by omega, h1, ?_⟩)
        rw [show 8 * 8 + p % 64 = p by omega]; exact h2
      · rw [ite_eq_right c2] at h1
        refine Or.inr ⟨p % 64, by omega, h1, ?_⟩
        rw [show 8 * 16 + p % 64 = p by omega]; exact h2

end NineSites.Topo
