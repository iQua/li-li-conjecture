import Supplement
import NineSites.Extract
import NineSites.TopoBits

set_option autoImplicit false

namespace NineSites.Supplement
open Topo Checker

/-- The distances at the supplementary point, in lexicographic order of the pairs. -/
def lengths : Array Nat := #[1, 2, 3, 3, 3, 3, 2, 4, 3, 2, 4, 2, 4, 3, 3, 3, 1, 3, 5, 4, 4, 2, 4, 2, 5, 3, 4, 4, 3, 5, 2, 3, 1, 5, 3, 2]

/-- Scale seven. Convert to the signed coordinates and pair order used by the checker. -/
def point : Array Int :=
  pairArray.foldl (fun xs ij =>
    let (i, j) := ij
    let q := i * (17 - i) / 2 + (j - i - 1)
    xs.push (7 - 2 * (lengths.getD q 0 : Int))) #[7]

def tab (i : Nat) : Table := if i = 0 then d0 else d1

def matchCopy (v : Array Int) : Option Copy :=
  let tag := (List.range 8).foldl (fun q j =>
    2 * q + if v.getD (place 0 (j + 1) - 1) 0 != 7 - point.getD (place 0 (j + 1)) 0 then 1 else 0) 0
  let copy (i : Nat) (p : Array Nat) : Option Copy :=
    some ⟨i, ⟨p, Array.replicate 9 false⟩, 1, 2⟩
  if tag == 0 then copy 0 #[0, 1, 3, 6, 5, 2, 8, 7, 4] else
  if tag == 3 then copy 1 #[2, 0, 3, 4, 1, 7, 5, 6, 8] else
  if tag == 4 then copy 0 #[1, 0, 2, 7, 4, 3, 8, 6, 5] else
  if tag == 13 then copy 0 #[2, 4, 1, 7, 0, 5, 6, 8, 3] else
  if tag == 15 then copy 0 #[3, 5, 0, 6, 1, 4, 7, 8, 2] else
  if tag == 52 then copy 1 #[0, 2, 7, 6, 8, 3, 5, 4, 1] else
  if tag == 80 then copy 0 #[4, 2, 5, 8, 3, 1, 6, 7, 0] else
  if tag == 112 then copy 0 #[5, 3, 4, 8, 2, 0, 7, 6, 1] else
  if tag == 173 then copy 1 #[7, 8, 0, 6, 2, 1, 4, 5, 3] else
  none

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem active : (tightRows point).length = 42 := by decide +kernel

def weight (w : UInt64) : Nat :=
  look w 0 + look w 8 + look w 16 + look w 24 +
  look w 32 + look w 40 + look w 48 + look w 56

def sizeOfMask (m : Mask) : Nat := weight m.a + weight m.b + weight m.c

theorem mask_ok (m : Mask) : sizeOfMask m = m.count := by
  simp only [sizeOfMask, Mask.count, pop_eq_look, weight]

def covered (a : Array Int) : Bool :=
  let x := point
  let v := (Array.range 36).map fun p => twice x a (p + 1)
  let copy := match matchCopy v with
    | some w => w.k < 2 && copyOk x a (tab w.k) w
    | none => false
  let rows := tightRows point
  let m := zeros a rows 0 ⟨0, 0, 0⟩
  copy || decide (sizeOfMask m < 35) || lowRank (rowVecs rows) m 35

theorem covers (a : Array Int) (h : covered a = true) :
    switchOk tab 2 matchCopy point (tightRows point) (rowVecs (tightRows point)) a = true := by
  unfold covered at h
  dsimp only at h
  rw [Bool.or_eq_true, Bool.or_eq_true, mask_ok] at h
  unfold switchOk
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, fewCommon, Bool.or_eq_true]
  rcases h with (h | h) | h
  · exact Or.inr h
  · exact Or.inl (Or.inr ⟨by rw [active]; decide, Or.inl h⟩)
  · exact Or.inl (Or.inr ⟨by rw [active]; decide, Or.inr h⟩)

def part (a b : Nat) : Bool := ((cutPoints.drop a).take (b - a)).all covered

theorem combine {a b : Nat} (hab : a ≤ b) (h : part a b = true)
    (r : (cutPoints.drop b).all covered = true) : (cutPoints.drop a).all covered = true := by
  unfold part at h
  have t := List.take_append_drop (b - a) (cutPoints.drop a)
  rw [← t, List.all_append, Bool.and_eq_true, List.drop_drop]
  exact ⟨h, by simpa only [show a + (b - a) = b by omega] using r⟩

theorem last : (cutPoints.drop 256).all covered = true := by decide +kernel

theorem checked (h : cutPoints.all covered = true) : pointOk tab 2 matchCopy point = true := by
  exact List.all_eq_true.mpr fun a ha => covers a (List.all_eq_true.mp h a ha)

theorem prices : ∀ k < 2, tab k ∈ Certified := by
  intro k hk
  interval_cases k
  · exact table0
  · exact table1

#print axioms checked
#print axioms prices

end NineSites.Supplement
