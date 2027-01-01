import NineSites.Quick
import NineSites.BudgetSound

set_option autoImplicit false

/-! # The bit count of the quicker homology test -/
namespace NineSites.Topo
open Finset

/-- The same byte `n` times. -/
def rep8 (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => c + 256 * rep8 c n

/-- Apply a function to `n` bytes. -/
def mapB (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => f (x % 256) + 256 * mapB f n (x / 256)

theorem bit8 (a b j : ℕ) (ha : a < 256) :
    (a + 256 * b).testBit j = if j < 8 then a.testBit j else b.testBit (j - 8) := by
  have := Nat.testBit_two_pow_mul_add b (i := 8) (b := a) (by simpa using ha) j
  rw [← this]; congr 1; omega

theorem and8 (a b c d : ℕ) (ha : a < 256) (hc : c < 256) :
    (a + 256 * b) &&& (c + 256 * d) = (a &&& c) + 256 * (b &&& d) := by
  have h : a &&& c < 256 := lt_of_le_of_lt Nat.and_le_left ha
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, bit8 _ _ _ ha, bit8 _ _ _ hc, bit8 _ _ _ h]
  split_ifs <;> rw [Nat.testBit_and]

theorem shr8 (a b c d k : ℕ) (ha : a < 256) (hk : k < 8) (hc : c < 2 ^ (8 - k)) :
    ((a + 256 * b) >>> k) &&& (c + 256 * d) = ((a >>> k) &&& c) + 256 * ((b >>> k) &&& d) := by
  have hc' : c < 256 := lt_of_lt_of_le hc (by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 - k ≤ 8 by omega); simpa using this)
  have h : (a >>> k) &&& c < 256 := lt_of_le_of_lt Nat.and_le_right hc'
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, bit8 _ _ _ ha, bit8 _ _ _ hc', bit8 _ _ _ h]
  by_cases h1 : j < 8
  · rw [ite_eq_left h1, ite_eq_left h1, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h2 : k + j < 8
    · rw [ite_eq_left h2]
    · have : c.testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this, Bool.and_false, Bool.and_false]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (by omega), Nat.testBit_and,
      Nat.testBit_shiftRight, show k + j - 8 = k + (j - 8) by omega]

def s1 (x : ℕ) : ℕ := x - ((x >>> 1) &&& 0x55)
def s2 (x : ℕ) : ℕ := (x &&& 0x33) + ((x >>> 2) &&& 0x33)
def s3 (x : ℕ) : ℕ := (x + (x >>> 4)) &&& 0x0f

theorem s1_le : ∀ x < 256, (x >>> 1) &&& 0x55 ≤ x := by decide +kernel
theorem s1_lt : ∀ x < 256, s1 x < 256 := by decide +kernel
theorem s2_lt : ∀ x < 256, s2 x < 256 := by decide +kernel
theorem s2_low : ∀ x < 256, s2 (s1 x) % 16 ≤ 4 ∧ s2 (s1 x) / 16 ≤ 4 := by decide +kernel
theorem s3_eq : ∀ x < 256, s3 (s2 (s1 x)) = byteCount x := by decide +kernel

theorem stage1 : ∀ (n x : ℕ), (x >>> 1) &&& rep8 0x55 n ≤ x ∧
    x - ((x >>> 1) &&& rep8 0x55 n) = mapB s1 n x + 256 ^ n * (x / 256 ^ n)
  | 0, x => by simp [rep8, mapB]
  | n + 1, x => by
    obtain ⟨h1, h2⟩ := stage1 n (x / 256)
    have hx : x = x % 256 + 256 * (x / 256) := (Nat.mod_add_div x 256).symm
    have ha : x % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have h3 := s1_le _ ha
    have e : (x >>> 1) &&& rep8 0x55 (n + 1) =
        ((x % 256) >>> 1 &&& 0x55) + 256 * ((x / 256) >>> 1 &&& rep8 0x55 n) := by
      conv_lhs => rw [hx]
      exact shr8 _ _ _ _ 1 ha (by norm_num) (by norm_num)
    have e2 : x / 256 ^ (n + 1) = x / 256 / 256 ^ n := by rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e, e2, mapB, pow_succ', mul_assoc]
    have e3 : s1 (x % 256) = x % 256 - ((x % 256) >>> 1 &&& 0x55) := rfl
    rw [e3]
    generalize (x % 256) >>> 1 &&& 0x55 = u at *
    generalize (x / 256) >>> 1 &&& rep8 0x55 n = v at *
    generalize 256 ^ n * (x / 256 / 256 ^ n) = t at *
    omega

theorem stage2 : ∀ (n x : ℕ), (x &&& rep8 0x33 n) + ((x >>> 2) &&& rep8 0x33 n) = mapB s2 n x
  | 0, x => by simp [rep8, mapB]
  | n + 1, x => by
    have h2 := stage2 n (x / 256)
    have hx : x = x % 256 + 256 * (x / 256) := (Nat.mod_add_div x 256).symm
    have ha : x % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have e : (x >>> 2) &&& rep8 0x33 (n + 1) =
        ((x % 256) >>> 2 &&& 0x33) + 256 * ((x / 256) >>> 2 &&& rep8 0x33 n) := by
      conv_lhs => rw [hx]
      exact shr8 _ _ _ _ 2 ha (by norm_num) (by norm_num)
    have e' : x &&& rep8 0x33 (n + 1) = (x % 256 &&& 0x33) + 256 * (x / 256 &&& rep8 0x33 n) := by
      conv_lhs => rw [hx]
      exact and8 _ _ _ _ ha (by norm_num)
    rw [e, e', mapB, ← h2]
    unfold s2; ring

/-- Both halves of all bytes are at most four. -/
def Small : ℕ → ℕ → Prop
  | 0, x => x = 0
  | n + 1, x => x % 16 ≤ 4 ∧ x % 256 / 16 ≤ 4 ∧ Small n (x / 256)

theorem stage3 : ∀ (n x : ℕ), Small n x → (x + (x >>> 4)) &&& rep8 0x0f n = mapB s3 n x
  | 0, x, _ => by simp [rep8, mapB]
  | n + 1, x, ⟨h1, h2, h3⟩ => by
    have ih := stage3 n (x / 256) h3
    have ha : x % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have hlow : x / 256 % 16 ≤ 4 := by
      cases n with
      | zero => have : x / 256 = 0 := h3; rw [this]; norm_num
      | succ n => exact h3.1
    have e1 : (x % 256) >>> 4 = x % 256 / 16 := Nat.shiftRight_eq_div_pow _ 4
    have e2 : x >>> 4 = x / 16 := Nat.shiftRight_eq_div_pow _ 4
    have e3 : (x / 256) >>> 4 = x / 256 / 16 := Nat.shiftRight_eq_div_pow _ 4
    have e : x + x >>> 4 = (x % 256 + x % 256 / 16 + 16 * (x / 256 % 16)) +
        256 * (x / 256 + (x / 256) >>> 4) := by rw [e2, e3]; omega
    have hc : x % 256 + x % 256 / 16 + 16 * (x / 256 % 16) < 256 := by omega
    rw [e]
    show _ &&& (0x0f + 256 * rep8 0x0f n) = _
    rw [and8 _ _ _ _ hc (by norm_num), ih, mapB]
    congr 1
    unfold s3
    rw [e1]
    have h15 : ∀ y : ℕ, y &&& 15 = y % 16 := fun y => Nat.and_two_pow_sub_one_eq_mod y 4
    rw [h15, h15]; omega

theorem mapB_lt {f : ℕ → ℕ} (hf : ∀ x < 256, f x < 256) : ∀ n x, mapB f n x < 256 ^ n
  | 0, x => by simp [mapB]
  | n + 1, x => by
    have h1 := hf (x % 256) (Nat.mod_lt _ (by norm_num))
    have h2 := mapB_lt hf n (x / 256)
    rw [mapB, pow_succ']; omega

theorem mapB_comp {f g : ℕ → ℕ} (hf : ∀ x < 256, f x < 256) : ∀ n x,
    mapB g n (mapB f n x) = mapB (fun y => g (f y)) n x
  | 0, x => rfl
  | n + 1, x => by
    have h1 := hf (x % 256) (Nat.mod_lt _ (by norm_num))
    have h2 : mapB f (n + 1) x = f (x % 256) + 256 * mapB f n (x / 256) := rfl
    rw [h2]
    show g ((f (x % 256) + 256 * mapB f n (x / 256)) % 256) + 256 * mapB g n
      ((f (x % 256) + 256 * mapB f n (x / 256)) / 256) = _
    rw [show (f (x % 256) + 256 * mapB f n (x / 256)) % 256 = f (x % 256) by omega,
      show (f (x % 256) + 256 * mapB f n (x / 256)) / 256 = mapB f n (x / 256) by omega, mapB_comp hf n]
    rfl

theorem mapB_congr {f g : ℕ → ℕ} (hf : ∀ x < 256, f x = g x) : ∀ n x, mapB f n x = mapB g n x
  | 0, x => rfl
  | n + 1, x => by
    unfold mapB; rw [hf _ (Nat.mod_lt _ (by norm_num)), mapB_congr hf n]

theorem small_map : ∀ n x, Small n (mapB (fun y => s2 (s1 y)) n x)
  | 0, x => rfl
  | n + 1, x => by
    have h0 := Nat.mod_lt x (show 0 < 256 by norm_num)
    obtain ⟨h1, h2⟩ := s2_low _ h0
    have h3 := s2_lt _ (s1_lt _ h0)
    have h4 := small_map n (x / 256)
    unfold mapB Small
    refine ⟨by omega, by omega, ?_⟩
    rwa [show (s2 (s1 (x % 256)) + 256 * mapB (fun y => s2 (s1 y)) n (x / 256)) / 256 =
      mapB (fun y => s2 (s1 y)) n (x / 256) by omega]

theorem byteCount_le (x : ℕ) : byteCount x ≤ 8 := by
  have := fun k => Bool.toNat_le (x.testBit k)
  unfold byteCount
  have a0 := this 0; have a1 := this 1; have a2 := this 2; have a3 := this 3
  have a4 := this 4; have a5 := this 5; have a6 := this 6; have a7 := this 7
  omega

theorem look_byte (w : UInt64) (k : ℕ) (hk : k + 8 ≤ 64) :
    look w k.toUInt64 = byteCount (w.toNat / 2 ^ k % 256) := by
  have h1 : (k.toUInt64).toNat = k := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h2 : ((w >>> k.toUInt64) &&& 255).toNat = (w.toNat >>> k) % 2 ^ 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have h3 : (w.toNat >>> k) % 2 ^ 8 < 256 := Nat.mod_lt _ (by norm_num)
  rw [look, h2, table, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h3,
    Option.getD_some, ← Nat.shiftRight_eq_div_pow]
  rfl

theorem mid_eq (l v h : ℕ) (hl : l < 2 ^ 56) (hv : v < 256) :
    (l + 2 ^ 56 * v + 2 ^ 64 * h) % 2 ^ 64 / 2 ^ 56 = v := by
  rw [Nat.add_mul_mod_self_left]; omega

theorem pop64_eq (w : UInt64) : (pop64 w).toNat = pop w := by
  set x := w.toNat with hx
  have hlt : x < 256 ^ 8 := by have := w.toNat_lt; simpa [hx] using this
  -- first stage
  obtain ⟨g1, g2⟩ := stage1 8 x
  rw [Nat.div_eq_of_lt hlt, mul_zero, add_zero] at g2
  have m1 : rep8 0x55 8 = 0x5555555555555555 := by decide +kernel
  have m2 : rep8 0x33 8 = 0x3333333333333333 := by decide +kernel
  have m3 : rep8 0x0f 8 = 0x0f0f0f0f0f0f0f0f := by decide +kernel
  have k1 : ((w >>> 1) &&& (0x5555555555555555 : UInt64)).toNat = (x >>> 1) &&& rep8 0x55 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, m1]; rfl
  have k2 : (w - ((w >>> 1) &&& (0x5555555555555555 : UInt64))).toNat = mapB s1 8 x := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [k1]; exact g1)), k1, ← g2]
  -- second stage
  set y := w - ((w >>> 1) &&& (0x5555555555555555 : UInt64)) with hy
  have g3 := stage2 8 y.toNat
  have b2 := mapB_lt s2_lt 8 y.toNat
  have k3 : ((y &&& (0x3333333333333333 : UInt64)) + ((y >>> 2) &&& (0x3333333333333333 : UInt64))).toNat =
      mapB (fun x => s2 (s1 x)) 8 x := by
    rw [UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight]
    have : (y.toNat &&& (0x3333333333333333 : UInt64).toNat) + (y.toNat >>> ((2 : UInt64).toNat % 64) &&&
        (0x3333333333333333 : UInt64).toNat) = mapB s2 8 y.toNat := by rw [← g3, m2]; rfl
    rw [this, Nat.mod_eq_of_lt (by simpa using b2), k2, mapB_comp s1_lt]
  -- third stage
  set z := (y &&& (0x3333333333333333 : UInt64)) + ((y >>> 2) &&& (0x3333333333333333 : UInt64)) with hz
  have hs : Small 8 z.toNat := by rw [k3]; exact small_map 8 x
  have g4 := stage3 8 z.toNat hs
  have hzlt : z.toNat + z.toNat >>> 4 < 2 ^ 64 := by
    have e : z.toNat >>> 4 = z.toNat / 16 := Nat.shiftRight_eq_div_pow _ 4
    rw [e]
    have hs' := hs
    simp only [Small] at hs'
    omega
  have k4 : ((z + (z >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)).toNat = mapB byteCount 8 x := by
    rw [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_shiftRight]
    have : (z.toNat + z.toNat >>> ((4 : UInt64).toNat % 64)) % 2 ^ 64 = z.toNat + z.toNat >>> 4 :=
      Nat.mod_eq_of_lt hzlt
    rw [this]
    have : (0x0f0f0f0f0f0f0f0f : UInt64).toNat = rep8 0x0f 8 := by rw [m3]; rfl
    rw [this, g4, k3, mapB_comp fun x hx => s2_lt _ (s1_lt _ hx)]
    exact mapB_congr s3_eq 8 x
  have k5 : pop64 w = (((z + (z >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)) *
      (0x0101010101010101 : UInt64)) >>> 56 := rfl
  rw [k5, UInt64.toNat_shiftRight, UInt64.toNat_mul, k4, pop_eq_look]
  have l : ∀ k : ℕ, k + 8 ≤ 64 → look w k.toUInt64 = byteCount (x / 2 ^ k % 256) := look_byte w
  have l0 : look w 0 = byteCount (x % 256) := by have := l 0 (by norm_num); simpa using this
  have l1 : look w 8 = _ := l 8 (by norm_num)
  have l2 : look w 16 = _ := l 16 (by norm_num)
  have l3 : look w 24 = _ := l 24 (by norm_num)
  have l4 : look w 32 = _ := l 32 (by norm_num)
  have l5 : look w 40 = _ := l 40 (by norm_num)
  have l6 : look w 48 = _ := l 48 (by norm_num)
  have l7 : look w 56 = _ := l 56 (by norm_num)
  rw [l0, l1, l2, l3, l4, l5, l6, l7]
  have h56 : (56 : UInt64).toNat % 64 = 56 := rfl
  have h01 : (0x0101010101010101 : UInt64).toNat = 0x0101010101010101 := rfl
  rw [h56, h01, Nat.shiftRight_eq_div_pow]
  simp only [mapB, Nat.div_div_eq_div_mul]
  norm_num only
  have c := fun y => byteCount_le y
  have c0 := c (x % 256); have c1 := c (x / 256 % 256); have c2 := c (x / 65536 % 256)
  have c3 := c (x / 16777216 % 256); have c4 := c (x / 4294967296 % 256)
  have c5 := c (x / 1099511627776 % 256); have c6 := c (x / 281474976710656 % 256)
  have c7 := c (x / 72057594037927936 % 256)
  generalize byteCount (x % 256) = v0 at *
  generalize byteCount (x / 256 % 256) = v1 at *
  generalize byteCount (x / 65536 % 256) = v2 at *
  generalize byteCount (x / 16777216 % 256) = v3 at *
  generalize byteCount (x / 4294967296 % 256) = v4 at *
  generalize byteCount (x / 1099511627776 % 256) = v5 at *
  generalize byteCount (x / 281474976710656 % 256) = v6 at *
  generalize byteCount (x / 72057594037927936 % 256) = v7 at *
  have hL : 282578800148737 * v0 + 282578800148736 * v1 + 282578800148480 * v2 + 282578800082944 * v3 + 282578783305728 * v4 + 282574488338432 * v5 + 281474976710656 * v6 < 2 ^ 56 := by omega
  have hV : v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 < 256 := by omega
  have e : (v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 *
      (v7 + 0)))))))) * 72340172838076673 = (282578800148737 * v0 + 282578800148736 * v1 + 282578800148480 * v2 + 282578800082944 * v3 + 282578783305728 * v4 + 282574488338432 * v5 + 281474976710656 * v6) + 2 ^ 56 * (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7) + 2 ^ 64 * (1 * v1 + 257 * v2 + 65793 * v3 + 16843009 * v4 + 4311810305 * v5 + 1103823438081 * v6 + 282578800148737 * v7) := by ring
  rw [e]
  exact mid_eq _ _ _ hL hV

end NineSites.Topo
