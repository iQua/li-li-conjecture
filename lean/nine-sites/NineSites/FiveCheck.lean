import NineSites.Five
import NineSites.TopoBits

set_option autoImplicit false

/-! The kernel evaluates the enumeration for five sites. The program counts bits with a large
table, which is slow in the kernel, so the evaluation uses a second way of counting. -/
namespace NineSites.Topo
open Finset

/-- The number of ones among the last `f` binary digits. -/
def digits : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => bif Nat.beq n 0 then 0 else n % 2 + digits f (n / 2)

theorem digits_eq : ∀ f n : ℕ, digits f n = ∑ i : Fin f, (n.testBit i.val).toNat
  | 0, n => by simp [digits]
  | f + 1, n => by
    rw [digits, Fin.sum_univ_succ, digits_eq f (n / 2)]
    have h : ∀ i : Fin f, n.testBit i.succ.val = (n / 2).testBit i.val := fun i => by
      rw [Fin.val_succ, Nat.testBit_succ]
    simp only [h]
    have h0 : (n.testBit (0 : Fin (f + 1)).val).toNat = n % 2 := by
      rw [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
    rw [h0]
    cases hn : Nat.beq n 0
    · rfl
    · rw [Nat.eq_of_beq_eq_true hn]; simp

def countK (m : Mask) : Nat := digits 64 m.a.toNat + digits 64 m.b.toNat + digits 64 m.c.toNat

theorem countK_eq (m : Mask) : m.count = countK m := by
  unfold Mask.count countK
  rw [pop_eq, pop_eq, pop_eq, digits_eq, digits_eq, digits_eq]

def crossK (d r : Nat) (zs : List Mask) (h : Int) (a : Ray) :
    List (Int × Ray) → List Ray → List Ray
  | [], acc => acc
  | (k, b) :: l, acc =>
    let com := a.z.inter b.z
    if countK com + 2 < d then crossK d r zs h a l acc
    else if zs.any (third com a.z b.z) then crossK d r zs h a l acc
    else crossK d r zs h a l (⟨com.set r, scale (combine h k a.y b.y)⟩ :: acc)

theorem crossK_eq (d r : ℕ) (zs : List Mask) (h : ℤ) (a : Ray) : ∀ (l : List (ℤ × Ray)) (acc : List Ray),
    cross d r zs h a l acc = crossK d r zs h a l acc
  | [], _ => rfl
  | (k, b) :: l, acc => by
    rw [cross, crossK, countK_eq]
    simp only [crossK_eq d r zs h a l]

def crossAllK (d r : Nat) (zs : List Mask) (neg : List (Int × Ray)) :
    List (Int × Ray) → List Ray → List Ray
  | [], acc => acc
  | (h, a) :: l, acc => crossAllK d r zs neg l (crossK d r zs h a neg acc)

theorem crossAllK_eq (d r : ℕ) (zs : List Mask) (neg : List (ℤ × Ray)) :
    ∀ (l : List (ℤ × Ray)) (acc : List Ray), crossAll d r zs neg l acc = crossAllK d r zs neg l acc
  | [], _ => rfl
  | (h, a) :: l, acc => by rw [crossAll, crossAllK, crossK_eq, crossAllK_eq d r zs neg l]

def insertAllK (d : Nat) : Nat → Nat → List Ray → List Ray
  | 0, _, l => l
  | n + 1, r, l => insertAllK d n (r + 1) (crossAllK d r (l.map (·.z)) (negative l) (positive l)
      (level r l ++ (positive l).map (·.2)))

theorem insertAllK_eq (d : ℕ) : ∀ (n r : ℕ) (l : List Ray), insertAll d n r l = insertAllK d n r l
  | 0, _, _ => rfl
  | n + 1, r, l => by rw [insertAll, insertAllK, insertAllK_eq d n, step, crossAllK_eq]

/-- The test with the second way of counting. -/
def check5K : Bool :=
  match base (front5.map enc) (rest5.map enc) duals5 0 with
  | some l => (insertAllK 11 29 11 l).all fun v => known5.any (v.z == ·)
  | none => false

set_option maxRecDepth 100000 in
theorem check5K_true : check5K = true := by decide +kernel

theorem check5_true : check5 = true := by
  have h := check5K_true
  unfold check5K at h
  unfold check5 rays
  rw [ite_eq_left (by decide)]
  split at h
  · rename_i l hl
    rw [hl]
    have e : insertAll (front5.map enc).length (rest5.map enc).length (front5.map enc).length l =
        insertAllK 11 29 11 l := insertAllK_eq 11 29 11 l
    simp only [e]
    exact h
  · exact absurd h (by simp)

end NineSites.Topo
