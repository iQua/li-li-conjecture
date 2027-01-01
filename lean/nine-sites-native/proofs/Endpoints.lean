import Fan

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

/-!
# Explicit endpoints

The representative numbers are indices in the list, starting at zero.
The proof depends on the displayed coordinates and can be checked without
loading the full list. The link to a particular file is a separate check.
-/
namespace NineSites.Supplement.Fan
open Finset NineSites.Topo NineSites.Cone NineSites.Met

def numbers : List Nat := [0, 2, 241, 242, 249, 313, 5654, 5663, 5682]

def representative (i : Nat) : Array Int :=
  if i == 0 then #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] else
  if i == 2 then #[3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1] else
  if i == 241 then #[2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, -1, -1, 0, 0] else
  if i == 242 then #[2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, -1, 0, 0, 0, 1, 1, -1, -1, 0, 0] else
  if i == 249 then #[2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 1, 1, -1, 1, 0, 0, 0, 1, -1, 1, -1, 0, 0] else
  if i == 313 then #[5, 5, 3, 3, 3, 3, 1, 1, 1, 3, 3, 1, 1, 3, -1, 1, 1, 1, -1, 3, 1, 1, 1, 1, -1, -1, 1, 1, -3, -1, -1, 1, 1, -1, 3, -1, 3] else
  if i == 5654 then #[5, 3, 3, 1, 3, 1, 1, 1, 3, 3, -1, 1, 3, -1, 3, 1, 1, -1, 3, -1, 1, 1, 1, -1, -1, 3, 1, 1, -3, -1, 1, 1, 1, 3, -1, 3, -1] else
  if i == 5663 then #[5, 3, 3, 1, 3, 1, 1, 1, 3, 3, -1, 1, 3, -1, 3, 1, 1, -1, 3, -1, 1, 1, 1, -1, -1, -1, 1, 1, -3, -1, 1, 1, 1, -1, 3, -1, 3] else
  if i == 5682 then #[5, 3, 3, 1, 3, 1, 1, 1, 3, 3, -1, 1, 3, -1, -1, 1, 1, -1, -1, 3, 1, 1, 1, -1, -1, -1, 1, 1, -3, -1, 1, 1, 1, -1, 3, -1, 3] else
  #[]

structure End where
  pair : J × J
  num : Nat
  s : Signed

def endpoints : List End :=
  [⟨(q5, q5), 2, ⟨#[0, 1, 2, 6, 3, 7, 4, 5, 8], #[true, true, true, true, true, true, false, true, false]⟩⟩,
   ⟨(q8, q8), 313, ⟨#[7, 6, 4, 5, 3, 0, 2, 8, 1], #[false, true, false, true, false, true, true, false, true]⟩⟩,
   ⟨(q10, q10), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, true, false, true, false, true, true, false, true]⟩⟩,
   ⟨(q11, q11), 313, ⟨#[0, 1, 5, 7, 8, 2, 6, 3, 4], #[false, false, false, false, false, false, true, false, false]⟩⟩,
   ⟨(q12, q12), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, true, true, true, false, false, false, false]⟩⟩,
   ⟨(q16, q16), 313, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, false, false, false, false, false, false]⟩⟩,
   ⟨(q17, q17), 2, ⟨#[6, 7, 0, 4, 1, 2, 8, 5, 3], #[false, true, false, false, false, true, true, true, true]⟩⟩,
   ⟨(q18, q18), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, false, false, false, true, false, false]⟩⟩,
   ⟨(q20, q20), 313, ⟨#[5, 8, 0, 7, 1, 4, 3, 6, 2], #[true, true, true, true, true, false, false, true, false]⟩⟩,
   ⟨(q23, q23), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, true, true, false, true, false, false]⟩⟩,
   ⟨(q24, q24), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, true, false, true, false, false, false, false]⟩⟩,
   ⟨(q25, q25), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, false, false, true, true, true, true]⟩⟩,
   ⟨(q26, q26), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, false, false, false, false, false, false]⟩⟩,
   ⟨(q30, q30), 313, ⟨#[4, 2, 8, 6, 5, 0, 7, 3, 1], #[false, false, true, true, true, false, false, false, false]⟩⟩,
   ⟨(q34, q34), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, false, false, false, false, true, true]⟩⟩,
   ⟨(q37, q37), 2, ⟨#[0, 1, 6, 4, 7, 2, 5, 8, 3], #[false, false, false, false, true, false, false, false, false]⟩⟩,
   ⟨(q38, q38), 0, ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[false, false, false, false, false, true, true, false, true]⟩⟩,
   ⟨(q39, q39), 313, ⟨#[2, 4, 0, 3, 1, 8, 7, 6, 5], #[false, false, false, false, false, true, true, true, true]⟩⟩,
   ⟨(q0, q2), 242, ⟨#[6, 5, 7, 8, 2, 0, 4, 3, 1], #[false, false, true, true, true, false, false, false, false]⟩⟩,
   ⟨(q0, q3), 249, ⟨#[6, 4, 7, 8, 5, 0, 2, 3, 1], #[false, false, true, false, true, false, false, false, false]⟩⟩,
   ⟨(q4, q2), 241, ⟨#[6, 2, 7, 8, 4, 0, 3, 5, 1], #[false, false, true, false, true, false, false, false, false]⟩⟩,
   ⟨(q4, q3), 242, ⟨#[7, 2, 6, 8, 5, 0, 3, 4, 1], #[false, false, true, false, true, false, false, false, false]⟩⟩,
   ⟨(q1, q19), 5654, ⟨#[0, 2, 1, 3, 5, 4, 7, 6, 8], #[false, false, false, false, false, false, false, false, false]⟩⟩,
   ⟨(q1, q22), 5663, ⟨#[0, 3, 1, 2, 4, 5, 6, 7, 8], #[false, false, false, false, false, false, false, false, false]⟩⟩,
   ⟨(q21, q19), 5663, ⟨#[3, 0, 5, 7, 8, 1, 6, 2, 4], #[false, false, false, false, false, false, true, false, false]⟩⟩,
   ⟨(q21, q22), 5682, ⟨#[2, 4, 0, 6, 3, 1, 7, 8, 5], #[true, true, true, true, true, true, false, true, true]⟩⟩,
   ⟨(q9, q33), 241, ⟨#[0, 1, 4, 2, 6, 3, 8, 5, 7], #[false, false, false, false, false, false, false, false, false]⟩⟩,
   ⟨(q9, q29), 242, ⟨#[0, 1, 5, 2, 6, 3, 8, 4, 7], #[false, false, false, false, false, false, false, false, false]⟩⟩,
   ⟨(q35, q33), 242, ⟨#[0, 1, 2, 4, 7, 5, 8, 3, 6], #[false, false, false, false, false, false, true, false, false]⟩⟩,
   ⟨(q35, q29), 249, ⟨#[0, 1, 4, 3, 6, 5, 8, 2, 7], #[false, false, false, false, false, false, true, false, false]⟩⟩,
   ⟨(q40, q41), 5663, ⟨#[3, 0, 6, 8, 2, 1, 7, 5, 4], #[true, true, false, false, false, true, false, true, true]⟩⟩,
   ⟨(q40, q36), 5654, ⟨#[5, 1, 8, 7, 4, 0, 6, 3, 2], #[true, true, false, false, false, true, true, true, true]⟩⟩,
   ⟨(q27, q41), 5682, ⟨#[3, 0, 5, 7, 1, 2, 8, 6, 4], #[false, false, true, false, true, false, false, false, false]⟩⟩,
   ⟨(q27, q36), 5663, ⟨#[6, 2, 3, 8, 0, 4, 5, 7, 1], #[true, true, false, true, false, true, true, false, true]⟩⟩,
   ⟨(q7, q32), 249, ⟨#[4, 6, 0, 3, 1, 7, 2, 8, 5], #[false, false, false, false, false, true, true, false, true]⟩⟩,
   ⟨(q7, q28), 242, ⟨#[5, 6, 0, 2, 1, 7, 4, 8, 3], #[false, false, false, false, false, true, true, true, true]⟩⟩,
   ⟨(q31, q32), 242, ⟨#[2, 7, 0, 4, 1, 6, 3, 8, 5], #[false, false, false, false, false, true, true, false, true]⟩⟩,
   ⟨(q31, q28), 241, ⟨#[2, 6, 0, 4, 1, 7, 3, 8, 5], #[false, false, false, false, false, true, true, false, true]⟩⟩,
   ⟨(q6, q15), 5663, ⟨#[0, 3, 1, 5, 4, 6, 7, 8, 2], #[false, false, false, false, false, true, false, true, true]⟩⟩,
   ⟨(q6, q14), 5654, ⟨#[1, 5, 0, 3, 2, 8, 6, 7, 4], #[true, true, true, true, true, false, false, false, false]⟩⟩,
   ⟨(q13, q15), 5682, ⟨#[0, 3, 2, 6, 4, 5, 8, 7, 1], #[false, false, false, false, false, true, true, false, true]⟩⟩,
   ⟨(q13, q14), 5663, ⟨#[2, 6, 4, 7, 1, 3, 5, 8, 0], #[true, true, true, false, true, false, false, true, false]⟩⟩]

def End.value (e : End) : Array Int := pulled (representative e.num) e.s

/-- The endpoint is feasible and reaches a previously strict boundary.
Its active slacks are supported on the indicated singleton or pair. -/
def End.valid (e : End) : Bool :=
  let w := e.value
  numbers.contains e.num && e.s.ok && isPoint w &&
    decide (0 < ev w (enc e.pair.1)) && decide (0 < ev w (enc e.pair.2)) &&
    (labels.all fun q => decide (q = e.pair.1 ∨ q = e.pair.2) || ev w (enc q) == 0) &&
    (codes.any fun c => decide (0 < ev point c.row) && ev w c.row == 0)

theorem matching : edges = endpoints.map End.pair := by rfl

private theorem block (i : Nat)
    (h : ((endpoints.drop i).take 3).all End.valid = true)
    (r : (endpoints.drop (i + 3)).all End.valid = true) :
    (endpoints.drop i).all End.valid = true := by
  rw [← List.take_append_drop 3 (endpoints.drop i), List.all_append, Bool.and_eq_true, List.drop_drop]
  exact ⟨h, r⟩

private theorem test0 : ((endpoints.drop 0).take 3).all End.valid = true := by decide +kernel
private theorem test3 : ((endpoints.drop 3).take 3).all End.valid = true := by decide +kernel
private theorem test6 : ((endpoints.drop 6).take 3).all End.valid = true := by decide +kernel
private theorem test9 : ((endpoints.drop 9).take 3).all End.valid = true := by decide +kernel
private theorem test12 : ((endpoints.drop 12).take 3).all End.valid = true := by decide +kernel
private theorem test15 : ((endpoints.drop 15).take 3).all End.valid = true := by decide +kernel
private theorem test18 : ((endpoints.drop 18).take 3).all End.valid = true := by decide +kernel
private theorem test21 : ((endpoints.drop 21).take 3).all End.valid = true := by decide +kernel
private theorem test24 : ((endpoints.drop 24).take 3).all End.valid = true := by decide +kernel
private theorem test27 : ((endpoints.drop 27).take 3).all End.valid = true := by decide +kernel
private theorem test30 : ((endpoints.drop 30).take 3).all End.valid = true := by decide +kernel
private theorem test33 : ((endpoints.drop 33).take 3).all End.valid = true := by decide +kernel
private theorem test36 : ((endpoints.drop 36).take 3).all End.valid = true := by decide +kernel
private theorem test39 : ((endpoints.drop 39).take 3).all End.valid = true := by decide +kernel

theorem allValid : endpoints.all End.valid = true := by
  change (endpoints.drop 0).all End.valid = true
  apply block 0 test0
  apply block 3 test3
  apply block 6 test6
  apply block 9 test9
  apply block 12 test12
  apply block 15 test15
  apply block 18 test18
  apply block 21 test21
  apply block 24 test24
  apply block 27 test27
  apply block 30 test30
  apply block 33 test33
  apply block 36 test36
  apply block 39 test39
  decide +kernel

#print axioms allValid
end NineSites.Supplement.Fan
