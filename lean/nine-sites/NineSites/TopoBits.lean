import NineSites.TopoChecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-! # The bit operations of the homology checker -/
namespace NineSites.Topo
open Finset

theorem bit_eq (w i : UInt64) (h : i.toNat < 64) : bit w i = w.toNat.testBit i.toNat := by
  have h1 : ((w >>> i) &&& 1).toNat = (w.toNat >>> i.toNat) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h]
    exact Nat.and_one_is_mod _
  rw [bit, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← h1]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]
  rfl

theorem idx (v : ℕ) : ((v % 64).toUInt64).toNat = v % 64 := by
  simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega

def Mask.toSet (m : Mask) : Finset (Fin 192) := univ.filter fun v => m.has v.val = true

theorem mem_toSet {m : Mask} {v : Fin 192} : v ∈ m.toSet ↔ m.has v.val = true := by
  simp [Mask.toSet]

theorem has_eq (m : Mask) (v : ℕ) : m.has v = (m.word v).toNat.testBit (v % 64) := by
  rw [Mask.has, bit_eq _ _ (by rw [idx]; exact Nat.mod_lt _ (by norm_num)), idx]

theorem has_inter (m n : Mask) (v : ℕ) : (m.inter n).has v = (m.has v && n.has v) := by
  rw [has_eq, has_eq, has_eq]
  simp only [Mask.word, Mask.inter]
  split_ifs <;> rw [UInt64.toNat_and, Nat.testBit_and]

theorem toSet_inter (m n : Mask) : (m.inter n).toSet = m.toSet ∩ n.toSet := by
  ext v
  rw [mem_inter, mem_toSet, mem_toSet, mem_toSet, has_inter, Bool.and_eq_true]

theorem sub_spec {m n : Mask} (h : m.sub n = true) : m.toSet ⊆ n.toSet := by
  simp only [Mask.sub, Bool.and_eq_true, beq_iff_eq] at h
  have e : m.inter n = m := by
    cases m; cases n; simp only [Mask.inter, Mask.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [← e, toSet_inter]
  exact inter_subset_right

theorem testBit_compl (w : UInt64) (i : ℕ) (hi : i < 64) :
    (~~~w).toNat.testBit i = !w.toNat.testBit i := by
  rw [← UInt64.toNat_toBitVec, ← UInt64.toNat_toBitVec, BitVec.testBit_toNat,
    BitVec.testBit_toNat, UInt64.toBitVec_not, BitVec.getLsbD_not]
  simp [hi]

theorem testBit_one_shift (j i : ℕ) (hi : i < 64) (hj : j < 64) :
    ((1 : UInt64) <<< j.toUInt64).toNat.testBit i = decide (i = j) := by
  have h1 : (j.toUInt64).toNat = j := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_shiftLeft, h1, Nat.mod_eq_of_lt hj, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  have : (1 : UInt64).toNat = 1 := rfl
  rw [this, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

theorem ones (i : ℕ) (hi : i < 64) : (~~~(0 : UInt64)).toNat.testBit i = true := by
  rw [testBit_compl _ _ hi]; simp

theorem has_but (v u : ℕ) (hv : v < 192) (hu : u < 192) :
    (Mask.but v).has u = !decide (u = v) := by
  have hm : ∀ x : ℕ, x % 64 < 64 := fun x => Nat.mod_lt _ (by norm_num)
  rw [has_eq]
  simp only [Mask.but, Mask.word]
  split_ifs with h1 h2 h3 h4 h5 h6 <;>
    first
      | (rw [testBit_compl _ _ (hm u), testBit_one_shift _ _ (hm u) (hm v)]
         congr 1
         rw [decide_eq_decide]
         omega)
      | (rw [ones _ (hm u)]
         have : u ≠ v := by omega
         simp [this])

theorem toSet_but {v : ℕ} (hv : v < 192) (m : Mask) :
    (m.inter (Mask.but v)).toSet = m.toSet.erase ⟨v, hv⟩ := by
  ext u
  rw [mem_toSet, has_inter, has_but v u.val hv u.isLt, mem_erase, mem_toSet, Bool.and_eq_true,
    and_comm]
  simp [Fin.ext_iff]

theorem has_full (u : ℕ) : full.has u = true := by
  rw [has_eq]
  simp only [full, Mask.word]
  split_ifs <;> exact ones _ (Nat.mod_lt _ (by norm_num))

theorem toSet_full : full.toSet = univ := by
  ext u; simp [mem_toSet, has_full]

/-! ### Counting -/

theorem byteCount_eq (x : ℕ) : byteCount x = ∑ i : Fin 8, (x.testBit i.val).toNat := by
  simp only [byteCount, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Fin.succ]
  omega

theorem look_eq (w : UInt64) (i : ℕ) (hi : i + 8 ≤ 64) :
    look w i.toUInt64 = ∑ j : Fin 8, (w.toNat.testBit (i + j.val)).toNat := by
  have h1 : (i.toUInt64).toNat = i := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h2 : ((w >>> i.toUInt64) &&& 255).toNat = (w.toNat >>> i) % 2 ^ 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have h3 : (w.toNat >>> i) % 2 ^ 8 < 256 := Nat.mod_lt _ (by norm_num)
  rw [look, h2, table, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h3,
    Option.getD_some, byteCount_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [j.isLt]

theorem bytes_get {N : ℕ} (f : Fin N → UInt8) (n : ℕ) (hn : n < N) :
    (ByteArray.mk (Array.ofFn f)).get! n = f ⟨n, hn⟩ := by
  show (Array.ofFn f)[n]! = _
  rw [getElem!_pos (Array.ofFn f) n (by simpa using hn), Array.getElem_ofFn]

theorem look2_eq (w : UInt64) (i : ℕ) (hi : i + 16 ≤ 64) :
    look2 w i.toUInt64 = look w i.toUInt64 + look w (i + 8).toUInt64 := by
  have h1 : ∀ k < 64, (k.toUInt64).toNat = k := fun k hk => by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h2 : ((w >>> i.toUInt64) &&& 65535).toNat = (w.toNat >>> i) % 2 ^ 16 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1 i (by omega), Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 16
  have h3 : (w.toNat >>> i) % 2 ^ 16 < 65536 := Nat.mod_lt _ (by norm_num)
  have h4 : ∀ k, k + 8 ≤ 64 → look w k.toUInt64 = byteCount ((w.toNat >>> k) % 2 ^ 8) := by
    intro k hk
    have h2 : ((w >>> k.toUInt64) &&& 255).toNat = (w.toNat >>> k) % 2 ^ 8 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1 k (by omega), Nat.mod_eq_of_lt (by omega)]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have h3 : (w.toNat >>> k) % 2 ^ 8 < 256 := Nat.mod_lt _ (by norm_num)
    rw [look, h2, table, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h3,
      Option.getD_some]
  have hb : ∀ x, byteCount x ≤ 8 := fun x => by
    have := fun k => Bool.toNat_le (x.testBit k)
    unfold byteCount
    have a0 := this 0; have a1 := this 1; have a2 := this 2; have a3 := this 3
    have a4 := this 4; have a5 := this 5; have a6 := this 6; have a7 := this 7
    omega
  rw [h4 i (by omega), h4 (i + 8) (by omega), look2, h2, wide]
  rw [bytes_get _ _ h3]
  have h6 : (w.toNat >>> i) % 2 ^ 16 % 256 = (w.toNat >>> i) % 2 ^ 8 := by omega
  have h7 : (w.toNat >>> i) % 2 ^ 16 / 256 = (w.toNat >>> (i + 8)) % 2 ^ 8 := by
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8]; omega
  simp only [h6, h7]
  have a := hb ((w.toNat >>> i) % 256)
  have b := hb ((w.toNat >>> (i + 8)) % 256)
  simp [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem pop_eq_look (w : UInt64) : pop w = look w 0 + look w 8 + look w 16 + look w 24 +
    look w 32 + look w 40 + look w 48 + look w 56 := by
  unfold pop
  by_cases h : (w == 0) = true
  · rw [ite_eq_left h]
    have : w = 0 := by simpa using h
    subst this
    decide +kernel
  · rw [ite_eq_right h]
    have a := look2_eq w 0 (by norm_num); have b := look2_eq w 16 (by norm_num)
    have c := look2_eq w 32 (by norm_num); have d := look2_eq w 48 (by norm_num)
    have a' : look2 w 0 = look w 0 + look w 8 := a
    have b' : look2 w 16 = look w 16 + look w 24 := b
    have c' : look2 w 32 = look w 32 + look w 40 := c
    have d' : look2 w 48 = look w 48 + look w 56 := d
    rw [a', b', c', d']; simp only [Nat.add_assoc]

theorem pop_eq (w : UInt64) : pop w = ∑ i : Fin 64, (w.toNat.testBit i.val).toNat := by
  have h : ∀ f : ℕ → ℕ, ∑ i : Fin 64, f i.val = ∑ b : Fin 8, ∑ j : Fin 8, f (8 * b.val + j.val) := by
    intro f
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (finProdFinEquiv (m := 8) (n := 8)) _ _ fun x => ?_).symm
    simp [finProdFinEquiv, add_comm]
  rw [h fun i => (w.toNat.testBit i).toNat, pop_eq_look]
  have e : ∀ b : ℕ, b < 8 → look w (8 * b).toUInt64 =
      ∑ j : Fin 8, (w.toNat.testBit (8 * b + j.val)).toNat := fun b hb => look_eq w _ (by omega)
  rw [Fin.sum_univ_eight]
  have e0 := e 0 (by norm_num); have e1 := e 1 (by norm_num); have e2 := e 2 (by norm_num)
  have e3 := e 3 (by norm_num); have e4 := e 4 (by norm_num); have e5 := e 5 (by norm_num)
  have e6 := e 6 (by norm_num); have e7 := e 7 (by norm_num)
  exact congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (congr (congrArg _
    (congr (congrArg _ (congr (congrArg _ (congr (congrArg _ e0) e1)) e2)) e3)) e4)) e5)) e6)) e7

theorem count_eq (m : Mask) : m.count = m.toSet.card := by
  have h : ∀ f : ℕ → ℕ, ∑ i : Fin 192, f i.val =
      ∑ i : Fin 64, f i.val + ∑ i : Fin 64, f (64 + i.val) + ∑ i : Fin 64, f (128 + i.val) := by
    intro f
    rw [show (192 : ℕ) = 64 + 64 + 64 from rfl, Fin.sum_univ_add, Fin.sum_univ_add]
    rfl
  have hm : ∀ i : Fin 64, i.val % 64 = i.val := fun i => Nat.mod_eq_of_lt i.isLt
  rw [Mask.toSet, card_filter, Mask.count, pop_eq, pop_eq, pop_eq]
  have e : ∀ v : ℕ, (if m.has v = true then 1 else 0) = (m.has v).toNat := fun v => by
    cases m.has v <;> rfl
  simp only [e]
  rw [h fun v => (m.has v).toNat]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_))
    (sum_congr rfl fun i _ => ?_)
  · have := i.isLt
    rw [has_eq, Mask.word, ite_eq_left (by omega), hm]
  · have := i.isLt
    rw [has_eq, Mask.word, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_mod_left, hm]
  · have := i.isLt
    rw [has_eq, Mask.word, ite_eq_right (by omega), ite_eq_right (by omega),
      show 128 + i.val = 64 * 2 + i.val by omega, Nat.mul_add_mod, hm]

end NineSites.Topo
