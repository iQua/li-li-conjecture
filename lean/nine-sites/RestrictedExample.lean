import NineSites.Loss.ChargeChecker

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-!
# Equality for a restricted certificate in the proof of the success bound

Row 1,237,407 of prices.bin (counting from zero). Keep sites 0 through 7.
The removed site 8 has antipode 1. The same ten unit cuts have charge
20 on both tests. The sum of the maximal distances, counting each pair
once, is 12 on all nine sites and 10 on the eight retained sites.

This example needs no data files.
-/

namespace NineSites.RestrictedExample
open Checker

def d : Table := expand #[
  2,1,1,1,1,2,2,2, 1,1,1,1,2,2,4, 2,2,2,1,3,3,
  2,2,1,3,3, 2,3,1,3, 3,1,3, 4,2, 2]

def cert : Cert := ⟨1, [(2,1), (4,1), (8,1), (16,1), (32,1),
  (76,1), (127,1), (176,1), (191,1), (254,1)]⟩

/-- Explicit transports for the primitive links. Every move is checked. -/
def flow : Flow := fun ns _ =>
  let x := (ns.getD 0 default).side
  let y := (ns.getD 2 default).side
  let z := (ns.getD 4 default).side
  if ns.size == 4 && ((x == 4 || x == 8) && y == 191 ||
                       (x == 16 || x == 32) && y == 127) then [(0, 3, 1)] else
  if ns.size != 6 then [] else
  if z == 257 then [(4, 3, 1), (2, 1, 1)] else
  if x == 2 then [(0, 5, 1), (4, 3, 1)] else
  if z == 254 && (x == 76 || x == 176) then [(0, 5, 1)] else []

/-- The function span counts maximal pairs in both orders. -/
theorem equality :
    checkSharpWith flow d cert = true ∧
    mem (antipodes d 8) 1 = true ∧
    2 * posWeight cert.cuts = 20 ∧
    span d 511 = 24 ∧ span d 255 = 20 ∧
    2 * posWeight cert.cuts = cert.scale * span d 255 := by
  decide +kernel

#print axioms equality
end NineSites.RestrictedExample
