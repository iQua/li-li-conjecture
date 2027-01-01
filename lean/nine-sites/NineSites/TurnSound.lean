import NineSites.QuickSound
import NineSites.VisitSound
import NineSites.CoordSound
import NineSites.Swift

set_option autoImplicit false

/-! # Row permutations on half bytes, and representatives of orbits -/
namespace NineSites.Topo
open Finset Module NineSites.Cone

theorem two_mask (m : Mask) (v : Fin 192) : v ∈ Two m.a m.b ↔ v.val < 128 ∧ v ∈ m.toSet := by
  rw [mem_two, mem_toSet, has_eq, has_eq]
  simp only [Mask.word]
  split_ifs with h1 h2
  · exact (and_iff_right (by omega)).symm
  · exact (and_iff_right (by omega)).symm
  · simp; omega

theorem nib_bit {b i j : ℕ} (hb : b < 16) (hi : i < 16) (hj : j < 64) :
    (b.toUInt64 <<< (4 * i).toUInt64).toNat.testBit j = true ↔ j / 4 = i ∧ b.testBit (j % 4) = true := by
  have h1 : b.toUInt64.toNat = b := by simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h2 : (4 * i).toUInt64.toNat = 4 * i := by simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_shiftLeft, h1, h2, Nat.mod_eq_of_lt (by omega : 4 * i < 64), Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  simp only [hj, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : j - 4 * i < 4 := by
      by_contra h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb
        (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ j - 4 * i by omega); simpa using this))] at h4
      exact absurd h4 (by decide)
    exact ⟨by omega, by rw [show j % 4 = j - 4 * i by omega]; exact h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨by omega, by rw [show j - 4 * i = j % 4 by omega]; exact h4⟩

theorem mem_nib {i b : ℕ} (hi : i < 32) (hb : b < 16) (p : Fin 192) :
    p ∈ (nib i b).toSet ↔ p.val / 4 = i ∧ b.testBit (p.val % 4) = true := by
  have hp := p.isLt
  rw [mem_toSet, has_eq]
  unfold nib
  by_cases h : i < 16
  · rw [ite_eq_left h]
    simp only [Mask.word]
    split_ifs with h1 h2
    · rw [Nat.mod_eq_of_lt h1, nib_bit hb h h1]
    · simp; omega
    · simp; omega
  · rw [ite_eq_right h]
    simp only [Mask.word]
    split_ifs with h1 h2
    · simp; omega
    · rw [nib_bit hb (by omega) (Nat.mod_lt _ (by norm_num)), show p.val % 64 % 4 = p.val % 4 by omega]
      exact and_congr_left fun _ => by omega
    · simp; omega

/-- Four bits of a word. -/
theorem dig_spec (w s : UInt64) {n : ℕ} (hs : s.toNat = 4 * n) (hn : n < 16) :
    ((w >>> s) &&& 15).toNat < 16 ∧ ∀ j < 4, ((w >>> s) &&& 15).toNat.testBit j = w.toNat.testBit (4 * n + j) := by
  have h : ((w >>> s) &&& 15).toNat = (w.toNat >>> (4 * n)) % 2 ^ 4 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [h]
  refine ⟨Nat.mod_lt _ (by norm_num), fun j hj => ?_⟩
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

theorem slot_eq (i d : UInt64) (hi : i.toNat < 32) (hd : d.toNat < 16) :
    ((i <<< 4) ||| d).toNat = 16 * i.toNat + d.toNat := by
  have h1 : (i <<< 4).toNat = i.toNat <<< 4 := by
    rw [UInt64.toNat_shiftLeft]
    refine Nat.mod_eq_of_lt ?_
    show i.toNat <<< 4 < _
    rw [Nat.shiftLeft_eq]; omega
  rw [UInt64.toNat_or, h1, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hd), Nat.shiftLeft_eq]
  omega

/-- The entries of the table. -/
theorem part_eq (g : Sym) (i w s : UInt64) {n : ℕ} (hs : s.toNat = 4 * n) (hn : n < 16) (hi : i.toNat < 32) :
    (Turn.make g).part i w s = g.act (nib i.toNat ((w >>> s) &&& 15).toNat) := by
  obtain ⟨h1, -⟩ := dig_spec w s hs hn
  unfold Turn.part Turn.make
  rw [slot_eq _ _ hi h1]
  have h2 : 16 * i.toNat + ((w >>> s) &&& 15).toNat < 512 := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h2, Option.getD_some]
  simp only
  rw [show (16 * i.toNat + ((w >>> s) &&& 15).toNat) / 16 = i.toNat by omega,
    show (16 * i.toNat + ((w >>> s) &&& 15).toNat) % 16 = ((w >>> s) &&& 15).toNat by omega]

variable {g : Sym} {γ : Equiv.Perm (Fin 192)}

theorem mem_part (hg : Rep g γ) (i w s : UInt64) {n : ℕ} (hs : s.toNat = 4 * n) (hn : n < 16)
    (hi : i.toNat < 32) (v : Fin 192) :
    v ∈ Two ((Turn.make g).part i w s).a ((Turn.make g).part i w s).b ↔ v.val < 128 ∧
      (γ.symm v).val / 4 = i.toNat ∧ w.toNat.testBit (4 * n + (γ.symm v).val % 4) = true := by
  obtain ⟨h1, h2⟩ := dig_spec w s hs hn
  rw [part_eq g i w s hs hn hi, two_mask, hg, mem_img, mem_nib hi h1, h2 _ (Nat.mod_lt _ (by norm_num))]

theorem mem_or4 (m n p q : Mask) (v : Fin 192) : v ∈ Two (or4 m n p q).a (or4 m n p q).b ↔
    (v ∈ Two m.a m.b ∨ v ∈ Two n.a n.b) ∨ v ∈ Two p.a p.b ∨ v ∈ Two q.a q.b := by
  unfold or4
  rw [two_or, two_or, two_or]
  simp only [mem_union]

theorem or16 (P : ℕ → Prop) : (((P 0 ∨ P 1) ∨ P 2 ∨ P 3) ∨ ((P 4 ∨ P 5) ∨ P 6 ∨ P 7)) ∨
    (((P 8 ∨ P 9) ∨ P 10 ∨ P 11) ∨ ((P 12 ∨ P 13) ∨ P 14 ∨ P 15)) ↔ ∃ n < 16, P n := by
  constructor
  · rintro ((((h | h) | h | h) | ((h | h) | h | h)) | ((h | h) | h | h) | ((h | h) | h | h)) <;>
      exact ⟨_, by norm_num, h⟩
  · rintro ⟨n, hn, h⟩
    interval_cases n
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem mem_half (hg : Rep g γ) (i w : UInt64) (hi : i.toNat = 0 ∨ i.toNat = 16) (v : Fin 192) :
    v ∈ Two ((Turn.make g).half i w).a ((Turn.make g).half i w).b ↔ v.val < 128 ∧
      (γ.symm v).val / 64 = i.toNat / 16 ∧ w.toNat.testBit ((γ.symm v).val % 64) = true := by
  have hadd : ∀ (k : UInt64) (n : ℕ), k.toNat = n → n < 16 → (i + k).toNat = i.toNat + n := fun k n h1 h2 => by
    rw [UInt64.toNat_add, h1]; omega
  let P : ℕ → Prop := fun n => v.val < 128 ∧ (γ.symm v).val / 4 = i.toNat + n ∧
    w.toNat.testBit ((γ.symm v).val % 64) = true
  have key : ∀ (i' s : UInt64) (n : ℕ), i'.toNat = i.toNat + n → s.toNat = 4 * n → n < 16 →
      (v ∈ Two ((Turn.make g).part i' w s).a ((Turn.make g).part i' w s).b ↔ P n) := by
    intro i' s n h1 h2 h3
    rw [mem_part hg i' w s h2 h3 (by omega), h1]
    refine and_congr_right fun _ => and_congr_right fun h4 => ?_
    rw [show 4 * n + (γ.symm v).val % 4 = (γ.symm v).val % 64 by omega]
  have k0 := key i 0 0 rfl (by decide) (by decide)
  have k1 := key (i + 1) 4 1 (hadd 1 1 (by decide) (by decide)) (by decide) (by decide)
  have k2 := key (i + 2) 8 2 (hadd 2 2 (by decide) (by decide)) (by decide) (by decide)
  have k3 := key (i + 3) 12 3 (hadd 3 3 (by decide) (by decide)) (by decide) (by decide)
  have k4 := key (i + 4) 16 4 (hadd 4 4 (by decide) (by decide)) (by decide) (by decide)
  have k5 := key (i + 5) 20 5 (hadd 5 5 (by decide) (by decide)) (by decide) (by decide)
  have k6 := key (i + 6) 24 6 (hadd 6 6 (by decide) (by decide)) (by decide) (by decide)
  have k7 := key (i + 7) 28 7 (hadd 7 7 (by decide) (by decide)) (by decide) (by decide)
  have k8 := key (i + 8) 32 8 (hadd 8 8 (by decide) (by decide)) (by decide) (by decide)
  have k9 := key (i + 9) 36 9 (hadd 9 9 (by decide) (by decide)) (by decide) (by decide)
  have k10 := key (i + 10) 40 10 (hadd 10 10 (by decide) (by decide)) (by decide) (by decide)
  have k11 := key (i + 11) 44 11 (hadd 11 11 (by decide) (by decide)) (by decide) (by decide)
  have k12 := key (i + 12) 48 12 (hadd 12 12 (by decide) (by decide)) (by decide) (by decide)
  have k13 := key (i + 13) 52 13 (hadd 13 13 (by decide) (by decide)) (by decide) (by decide)
  have k14 := key (i + 14) 56 14 (hadd 14 14 (by decide) (by decide)) (by decide) (by decide)
  have k15 := key (i + 15) 60 15 (hadd 15 15 (by decide) (by decide)) (by decide) (by decide)
  have all : v ∈ Two ((Turn.make g).half i w).a ((Turn.make g).half i w).b ↔ ∃ n < 16, P n := by
    rw [← or16, ← k0, ← k1, ← k2, ← k3, ← k4, ← k5, ← k6, ← k7, ← k8, ← k9, ← k10, ← k11, ← k12, ← k13,
      ← k14, ← k15, ← mem_or4, ← mem_or4, ← mem_or4, ← mem_or4, ← mem_or4]
    rfl
  rw [all]
  clear all key hadd k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
  constructor
  · rintro ⟨n, hn, h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(γ.symm v).val / 4 - i.toNat, by omega, h1, by omega, h3⟩

theorem act_eq (g : Turn) (m : Mask) : g.act m =
    ⟨(g.half 0 m.a).a ||| (g.half 16 m.b).a, (g.half 0 m.a).b ||| (g.half 16 m.b).b, 0⟩ := rfl

/-- The image of a set of rows below 128 that stays below 128. -/
theorem turn_act (hg : Rep g γ) {m : Mask} (h1 : ∀ p ∈ m.toSet, p.val < 128)
    (h2 : ∀ p ∈ img γ m.toSet, p.val < 128) : ((Turn.make g).act m).toSet = img γ m.toSet := by
  have m0 := fun v => mem_half hg 0 m.a (Or.inl rfl) v
  have m1 := fun v => mem_half hg 16 m.b (Or.inr rfl) v
  rw [act_eq]
  generalize (Turn.make g).half 0 m.a = x at m0 ⊢
  generalize (Turn.make g).half 16 m.b = y at m1 ⊢
  change Two (x.a ||| y.a) (x.b ||| y.b) = _
  ext v
  rw [two_or, mem_union, m0, m1, mem_img]
  constructor
  · intro h
    rw [mem_toSet, has_eq]
    rcases h with ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩
    · have h3 : (γ.symm v).val / 64 = 0 := h3
      rw [Mask.word, ite_eq_left (by omega)]; exact h4
    · have h3 : (γ.symm v).val / 64 = 1 := h3
      rw [Mask.word, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h4
  · intro h
    have h3 := h1 _ h
    have h4 := h2 v (mem_img.2 h)
    rw [mem_toSet, has_eq, Mask.word] at h
    by_cases h5 : (γ.symm v).val < 64
    · rw [ite_eq_left h5] at h
      exact Or.inl ⟨h4, by show _ = 0; omega, h⟩
    · rw [ite_eq_right h5, ite_eq_left h3] at h
      exact Or.inr ⟨h4, by show _ = 1; omega, h⟩

/-! ### Representatives -/

theorem chain_spec (n : ℕ) : ∀ (fuel : ℕ) (G : List Sym), ∀ ps ∈ chain n fuel G, ∀ p ∈ ps,
    ∃ g ∈ G, p.to = Turn.make g
  | 0, G, ps, h => by simp [chain] at h
  | fuel + 1, G, ps, h => by
    intro p hp
    unfold chain at h
    generalize widest G n (0, 0) = b at h
    obtain ⟨p0, k⟩ := b
    dsimp only at h
    split_ifs at h
    · simp at h
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 hp
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hq
      exact ⟨g, List.mem_of_find?_eq_some hg, rfl⟩
    · obtain ⟨g, hg, e⟩ := chain_spec n fuel _ ps h p hp
      exact ⟨g, (List.mem_filter.1 hg).1, e⟩

theorem best_cons (z : Mask) (a b : UInt64) (p : Probe) (ps : List Probe) (s : UInt64) (l : List (Turn × Mask)) :
    ∃ t, best z a b (p :: ps) s l = if s < t then best z a b ps s l
      else if t < s then best z a b ps t [(p.to, z)] else best z a b ps s ((p.to, z) :: l) :=
  ⟨p.score a b, by rw [best]⟩

theorem best_spec (z : Mask) (a b : UInt64) (Q : Turn × Mask → Prop) : ∀ (ps : List Probe) (s : UInt64)
    (l : List (Turn × Mask)), (∀ p ∈ ps, Q (p.to, z)) → (∀ q ∈ l, Q q) → ∀ q ∈ (best z a b ps s l).2, Q q
  | [], _, _, _, h => h
  | p :: ps, s, l, h1, h2 => by
    have h3 : ∀ q ∈ ps, Q (q.to, z) := fun q hq => h1 q (List.mem_cons_of_mem _ hq)
    obtain ⟨t, e⟩ := best_cons z a b p ps s l
    rw [e]
    split_ifs
    · exact best_spec z a b Q ps _ _ h3 h2
    · exact best_spec z a b Q ps _ _ h3 (by simpa using h1 p List.mem_cons_self)
    · refine best_spec z a b Q ps _ _ h3 fun q hq => ?_
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h1 p List.mem_cons_self
      · exact h2 q hq

theorem turnAll_spec : ∀ (r : List (Turn × Mask)) (l : List Mask), ∀ y ∈ turnAll r l,
    y ∈ l ∨ ∃ q ∈ r, y = q.1.act q.2
  | [], l, y, h => Or.inl h
  | (g, z) :: r, l, y, h => by
    rcases turnAll_spec r _ y h with h | ⟨q, hq, e⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
      · exact Or.inl h
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem leastOf_spec : ∀ (l : List Mask) (m : Mask) (k : ℕ), (leastOf l m k).1 = m ∨ (leastOf l m k).1 ∈ l
  | [], m, k => Or.inl rfl
  | n :: l, m, k => by
    unfold leastOf
    split_ifs
    · rcases leastOf_spec l n 1 with h | h
      · right; rw [h]; exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact (leastOf_spec l m (k + 1)).imp_right (List.mem_cons_of_mem _)
    · exact (leastOf_spec l m k).imp_right (List.mem_cons_of_mem _)

/-- A property that passes to images holds for the representative. -/
theorem settle_spec (z : Mask) (Q : Mask → Prop) (hz : Q z) : ∀ (c : List (List Probe)) (zs : List Mask),
    (∀ ps ∈ c, ∀ p ∈ ps, ∀ y, Q y → Q (p.to.act y)) → (∀ y ∈ zs, Q y) → Q (settle z c zs).1
  | [], [], _, _ => hz
  | [], y :: l, _, h => by
    rcases leastOf_spec l y 1 with e | e
    · show Q (leastOf l y 1).1
      rw [e]; exact h y List.mem_cons_self
    · exact h _ (List.mem_cons_of_mem _ e)
  | ps :: c, zs, hc, h => by
    unfold settle
    refine settle_spec z Q hz c _ (fun ps' h' => hc ps' (List.mem_cons_of_mem _ h')) fun y hy => ?_
    rcases turnAll_spec _ _ y hy with hy | ⟨q, hq, rfl⟩
    · simp at hy
    have key : ∀ (zs : List Mask) (r : UInt64 × List (Turn × Mask)), (∀ y ∈ zs, Q y) →
        (∀ q ∈ r.2, Q (q.1.act q.2)) →
        ∀ q ∈ (zs.foldl (fun r z => best z z.a z.b ps r.1 r.2) r).2, Q (q.1.act q.2) := by
      intro zs
      induction zs with
      | nil => exact fun r _ h => h
      | cons y zs ih =>
        intro r h1 h2
        refine ih _ (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) ?_
        exact best_spec y y.a y.b (fun q => Q (q.1.act q.2)) ps r.1 r.2
          (fun p hp => hc ps List.mem_cons_self p hp y (h1 y List.mem_cons_self)) h2
    exact key zs _ h (by simp) q hq

end NineSites.Topo
