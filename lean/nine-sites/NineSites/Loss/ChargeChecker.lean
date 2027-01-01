import NineSites.GeneralChecker

/-!
# An executable checker for the constant two

An accepted certificate proves the price inequality of a protocol with success probability `π` with
the error `charge / scale * log (1 / π)`. This file computes the charge from the certificate and
compares it with the total length of the maximal pairs, where every pair is counted in both orders.
The comparison is made for the whole table and for every table that arises from it by leaving out
sites which have an antipode among the sites that are kept. In this way the tables on nine sites
also serve for fewer sites. The file uses only core Lean.
-/
set_option autoImplicit false
namespace NineSites.Checker

/-- The sites `z` such that all sites lie between `x` and `z`. -/
def antipodes (D : Table) (x : Fin 9) : Nat :=
  or9 fun z => if x != z && all9 fun k => D.at x k + D.at k z == D.at x z then 1 <<< z.val else 0

/-- The pair is maximal among the sites in `A`. -/
def isMaxIn (D : Table) (A : Nat) (x y : Fin 9) : Bool :=
  mem A x && mem A y && x != y && all9 fun k => !mem A k || k == x || k == y ||
    (decide (D.at x k < D.at x y + D.at y k) && decide (D.at y k < D.at x y + D.at x k))

@[inline] def add9 (f : Fin 9 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

/-- The total length of the ordered pairs that are maximal among the sites in `A`. -/
def span (D : Table) (A : Nat) : Nat :=
  add9 fun x => add9 fun y => if isMaxIn D A x y then D.at x y else 0

/-- For every set `A` that contains an antipode of each site outside it, the charge is at most the
scale times the span of `A`. -/
def within (D : Table) (charge scale : Nat) : Bool :=
  let tab := #[antipodes D 0, antipodes D 1, antipodes D 2, antipodes D 3, antipodes D 4,
    antipodes D 5, antipodes D 6, antipodes D 7, antipodes D 8]
  (List.range 512).all fun A =>
    !(all9 fun z => mem A z || tab.getD z.val 0 &&& A != 0) || decide (charge ≤ scale * span D A)

/-! ### Signed certificates -/

/-- The total of the positive weights. -/
def posWeight (cuts : List (Nat × Int)) : Nat := cuts.foldr (fun c acc => c.2.toNat + acc) 0

/-- A signed certificate whose charge is small enough. -/
def checkSharpWith (flow : Flow) (D : Table) (c : Cert) : Bool :=
  checkWith flow D c && within D (2 * posWeight c.cuts) c.scale

/-- The test run by the native program. -/
def checkSharp (D : Table) (c : Cert) : Bool := checkSharpWith findFlow D c

/-! ### General certificates -/

/-- No link of `F` enters `y`, and no pair of `U` starts at `y`. -/
def idle (F U : Nat) (y : Fin 9) : Bool := all9 fun z => !pm F z y && !pm U y z

/-- Every pair of `U` lies in `T` or ends at an idle site. -/
def inside (F U T : Nat) : Bool :=
  all9 fun x => all9 fun y => !pm U x y || (mem T x && mem T y) || idle F U y

/-- The number of splittings that may cost something. -/
def splitCost : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | T :: cs, F, U =>
    (if inside F U T || inside F U (511 ^^^ T) then 0 else 1) +
      splitCost cs (F &&& sq (511 ^^^ T)) (U &&& sq (511 ^^^ T))

/-- The charge of `a` times a residual. -/
def residualCost (L : Nat) (a : Int) (F U : Nat) (cs : List Nat) : Nat :=
  if F == L then (if U == 0 then 0 else (-a).toNat) else a.toNat * splitCost cs F U

/-- The charge of a row. -/
def rowCost (L : Nat) : Row → Nat
  | .qord .. => 0
  | .qsum a W U cs => a.toNat + residualCost L a (L &&& sq W) U cs
  | .budget .. => 0
  | .sub k F U F' U' c1 c2 c3 c4 =>
    residualCost L k (F ||| F') (U ||| U') c1 + residualCost L k (F &&& F') (U &&& U') c2 +
      (residualCost L (-(k : Int)) F U c3 + residualCost L (-(k : Int)) F' U' c4)
  | .mon k F U F' U' c1 c2 => residualCost L k F' U' c1 + residualCost L (-(k : Int)) F U c2

def allCost (L : Nat) (rs : List Row) : Nat := rs.foldr (fun r acc => rowCost L r + acc) 0

/-- A general certificate whose charge is small enough. -/
def checkGeneralSharp (D : Table) (c : GenCert) : Bool :=
  checkGeneral D c && within D (allCost (pairMask (isPrim D)) c.rows) c.scale

end NineSites.Checker
