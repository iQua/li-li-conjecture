import NineSites.Summary
set_option autoImplicit false

/-!
# The two supplementary tables

These are the last two tables, which occur only at the supplementary point.

For each primitive link the state array supplies the two sides used below as a
lookup key. A lookup can only suggest transfers. The kernel reduces the complete
check, including the legality and budget of every transfer, on these literal
prices. The choice of lookup keys and the algorithm that found the transfers
need no correctness assumptions.
-/

namespace NineSites.Supplement
open Checker

def d0 : Table := expand #[1, 3, 2, 4, 3, 3, 2, 3, 2, 3, 3, 4, 2, 3, 4, 3, 1, 4, 4, 3, 2, 4, 1, 3, 4, 5, 5, 3, 2, 3, 2, 3, 4, 5, 2, 5]

def c0 : Cert := ⟨1, [(2, 1), (3, 1), (8, 1), (32, 1), (35, -1), (104, 1), (128, 1), (136, -1), (144, 1), (156, 1), (169, 1), (171, 1), (187, -1), (191, 1), (251, 1), (253, -1), (255, 1)]⟩

def d1 : Table := expand #[4, 1, 3, 2, 4, 4, 2, 4, 3, 1, 2, 4, 4, 4, 2, 2, 3, 3, 5, 3, 3, 3, 5, 3, 3, 3, 2, 2, 4, 4, 2, 2, 4, 4, 2, 6]

def c1 : Cert := ⟨1, [(1, 1), (4, 1), (10, 1), (11, -1), (16, 1), (64, 1), (68, -1), (128, 1), (141, 1), (144, -1), (155, 1), (160, 1), (181, 1), (189, -1), (191, 1), (240, 1), (253, 1)]⟩

def f0 : Flow := fun ns _ =>
  let k := ns.size
  let x := (ns.getD 0 default).side
  let y := (ns.getD 4 default).side
  if k == 6 && x == 509 && y == 253 then [(2, 4, 1), (5, 1, 1)] else
  if k == 12 && x == 3 && y == 35 then [(5, 11, 1), (10, 8, 1), (0, 4, 1), (9, 3, 1)] else
  if k == 12 && x == 3 && y == 383 then [(3, 9, 1), (10, 6, 1), (7, 5, 1), (0, 2, 1)] else
  if k == 18 && x == 3 && y == 169 then [(15, 17, 1), (4, 14, 1), (9, 11, 1), (6, 8, 1), (3, 7, 1), (0, 2, 1)] else
  if k == 16 && x == 2 && y == 35 then [(0, 14, 1), (11, 13, 1), (8, 10, 1), (5, 9, 1), (15, 7, 1), (2, 4, 1)] else
  if k == 14 && x == 503 && y == 375 then [(12, 10, 1), (11, 7, 1), (6, 4, 1), (5, 1, 1)] else
  if k == 6 && x == 367 && y == 260 then [(4, 2, 1), (3, 1, 1)] else
  if k == 8 && x == 156 && y == 253 then [(5, 7, 1), (0, 4, 1)] else
  if k == 10 && x == 8 && y == 476 then [(7, 9, 1), (0, 6, 1), (8, 4, 1), (5, 3, 1)] else
  if k == 10 && x == 407 && y == 156 then [(7, 9, 1), (2, 6, 1)] else
  if k == 8 && x == 383 && y == 342 then [(4, 2, 1), (3, 1, 1)] else
  if k == 12 && x == 32 && y == 169 then [(9, 11, 1), (4, 8, 1), (3, 7, 1), (0, 2, 1)] else
  if k == 14 && x == 32 && y == 104 then [(3, 11, 1), (12, 8, 1), (9, 7, 1), (0, 2, 1)] else
  if k == 8 && x == 104 && y == 253 then [(5, 7, 1), (0, 4, 1)] else
  []

def f1 : Flow := fun ns _ =>
  let k := ns.size
  let x := (ns.getD 0 default).side
  let y := (ns.getD 4 default).side
  if k == 10 && x == 1 && y == 11 then [(5, 9, 1), (8, 6, 1), (0, 4, 1), (7, 3, 1)] else
  if k == 12 && x == 1 && y == 495 then [(3, 11, 1), (10, 8, 1), (9, 5, 1), (0, 2, 1)] else
  if k == 12 && x == 1 && y == 383 then [(3, 9, 1), (10, 6, 1), (7, 5, 1), (0, 2, 1)] else
  if k == 6 && x == 370 && y == 258 then [(4, 2, 1), (3, 1, 1)] else
  if k == 16 && x == 10 && y == 495 then [(3, 13, 1), (14, 10, 1), (11, 9, 1), (8, 6, 1), (7, 5, 1), (0, 2, 1)] else
  if k == 8 && x == 10 && y == 155 then [(3, 5, 1), (0, 2, 1)] else
  if k == 12 && x == 4 && y == 500 then [(7, 9, 1), (0, 6, 1), (8, 4, 1), (5, 3, 1)] else
  if k == 10 && x == 4 && y == 141 then [(3, 7, 1), (0, 2, 1)] else
  if k == 14 && x == 4 && y == 141 then [(0, 13, 1), (9, 11, 1), (4, 8, 1), (3, 2, 1)] else
  if k == 18 && x == 10 && y == 447 then [(13, 15, 1), (8, 12, 1), (3, 11, 1), (10, 6, 1), (7, 5, 1), (0, 2, 1)] else
  if k == 14 && x == 10 && y == 383 then [(3, 9, 1), (10, 6, 1), (7, 5, 1), (0, 2, 1)] else
  if k == 8 && x == 16 && y == 155 then [(3, 5, 1), (0, 2, 1)] else
  if k == 16 && x == 16 && y == 443 then [(13, 15, 1), (10, 12, 1), (7, 9, 1), (0, 6, 1), (8, 4, 1), (5, 3, 1)] else
  if k == 12 && x == 447 && y == 160 then [(9, 11, 1), (6, 8, 1), (4, 2, 1), (3, 1, 1)] else
  if k == 8 && x == 383 && y == 367 then [(6, 4, 1), (5, 1, 1)] else
  if k == 8 && x == 64 && y == 240 then [(3, 7, 1), (0, 2, 1)] else
  []

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem table0 : d0 ∈ Certified :=
  Or.inl ⟨f0, c0, by decide +kernel⟩

theorem table1 : d1 ∈ Certified :=
  Or.inl ⟨f1, c1, by decide +kernel⟩

theorem price0 : PriceOK (dist d0) := Certified.price table0
theorem price1 : PriceOK (dist d1) := Certified.price table1

#print axioms price0
#print axioms price1

end NineSites.Supplement
