import NineSites.Remove
import NineSites.Checker

set_option autoImplicit false

/-!
# Semimetrics at a point

Core Lean only. A point `(t, r)` and a pattern of signs `a` give the matrix `t - a r`. A positive
extreme semimetric is of this form, for some point in the list, up to relabeling and scaling.
`pointOk` checks all patterns at one point: the matrix has a zero, or the point and the cut `a`
have too few common rows, or the matrix is a copy of a table in a second list.
-/
namespace NineSites.Topo
open NineSites.Checker

/-- All lists of `n` signs. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (patterns n).flatMap fun l => [false :: l, true :: l]

def cutSigned (l : List Bool) : Signed := ⟨Array.range 9, (false :: l).toArray⟩

/-- The cuts, with a positive first sign. -/
def cutPoints : List (Array Int) :=
  (patterns 8).map fun l => pulled (Array.replicate 37 1) (cutSigned l)

/-- The entries of the matrix. -/
@[inline] def twice (x a : Array Int) (p : Nat) : Int := x.getD 0 0 - a.getD p 0 * x.getD p 0

/-- `u` times the matrix is `v` times table number `k` after the relabeling `s`. -/
structure Copy where
  k : Nat
  s : Signed
  u : Nat
  v : Nat

def copyOk (x a : Array Int) (D : Table) (w : Copy) : Bool :=
  w.s.ok && 0 < w.u && 0 < w.v && all9 fun i => all9 fun j =>
    (w.u : Int) * twice x a (place i j) ==
      (w.v : Int) * ((D.getD (9 * w.s.at i + w.s.at j) 0 : Nat) : Int)

def fewCommon (vs : Array (Array Int)) (m : Mask) : Bool := m.count < 35 || lowRank vs m 35

def switchOk (tab : Nat → Table) (n : Nat) (find : Array Int → Option Copy) (x : Array Int)
    (rows : List Row) (vs : Array (Array Int)) (a : Array Int) : Bool :=
  (List.range 36).any (fun p => twice x a (p + 1) == 0) ||
  (rows.length ≤ 192 && fewCommon vs (zeros a rows 0 ⟨0, 0, 0⟩)) ||
  match find ((Array.range 36).map fun p => twice x a (p + 1)) with
  | some w => w.k < n && copyOk x a (tab w.k) w
  | none => false

def pointOk (tab : Nat → Table) (n : Nat) (find : Array Int → Option Copy) (x : Array Int) : Bool :=
  let rows := tightRows x
  let vs := rowVecs rows
  cutPoints.all (switchOk tab n find x rows vs)

/-- Table number `k` in a file with 36 bytes per table. -/
def tableAt (b : ByteArray) (k : Nat) : Table :=
  expand ((Array.range 36).map fun i => (b.get! (36 * k + i)).toNat)

end NineSites.Topo
