import NineSites.Coord

set_option autoImplicit false

/-!
# Five sites

The cone of five sites has the sixteen cuts and sixteen switchings of the constant vector as its
rays. The kernel evaluates the enumeration.
-/
namespace NineSites.Topo

def front5 : List (RowIx 5) :=
  [⟨(0, 1, 2, false, false), by decide⟩, ⟨(0, 1, 2, false, true), by decide⟩, ⟨(0, 1, 2, true,
   false), by decide⟩, ⟨(0, 1, 2, true, true), by decide⟩, ⟨(0, 1, 3, false, false), by decide⟩,
   ⟨(0, 1, 3, true, false), by decide⟩, ⟨(0, 2, 3, false, false), by decide⟩, ⟨(0, 1, 4, false,
   false), by decide⟩, ⟨(0, 1, 4, true, false), by decide⟩, ⟨(0, 2, 4, false, false), by
   decide⟩, ⟨(0, 3, 4, false, false), by decide⟩]

def rest5 : List (RowIx 5) :=
  [⟨(0, 1, 3, false, true), by decide⟩, ⟨(0, 1, 3, true, true), by decide⟩, ⟨(0, 2, 3, false,
   true), by decide⟩, ⟨(0, 2, 3, true, false), by decide⟩, ⟨(0, 2, 3, true, true), by decide⟩,
   ⟨(1, 2, 3, false, false), by decide⟩, ⟨(1, 2, 3, false, true), by decide⟩, ⟨(1, 2, 3, true,
   false), by decide⟩, ⟨(1, 2, 3, true, true), by decide⟩, ⟨(0, 1, 4, false, true), by decide⟩,
   ⟨(0, 1, 4, true, true), by decide⟩, ⟨(0, 2, 4, false, true), by decide⟩, ⟨(0, 2, 4, true,
   false), by decide⟩, ⟨(0, 2, 4, true, true), by decide⟩, ⟨(1, 2, 4, false, false), by decide⟩,
   ⟨(1, 2, 4, false, true), by decide⟩, ⟨(1, 2, 4, true, false), by decide⟩, ⟨(1, 2, 4, true,
   true), by decide⟩, ⟨(0, 3, 4, false, true), by decide⟩, ⟨(0, 3, 4, true, false), by decide⟩,
   ⟨(0, 3, 4, true, true), by decide⟩, ⟨(1, 3, 4, false, false), by decide⟩, ⟨(1, 3, 4, false,
   true), by decide⟩, ⟨(1, 3, 4, true, false), by decide⟩, ⟨(1, 3, 4, true, true), by decide⟩,
   ⟨(2, 3, 4, false, false), by decide⟩, ⟨(2, 3, 4, false, true), by decide⟩, ⟨(2, 3, 4, true,
   false), by decide⟩, ⟨(2, 3, 4, true, true), by decide⟩]

def duals5 : List (Array Int) :=
  [#[1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1], #[1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1], #[1, -1,
   1, -1, -1, 1, -1, -1, 1, -1, 1], #[1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1], #[0, 0, 0, 0, 1, 1,
   -1, 0, 0, 0, -1], #[0, 0, 0, 0, 1, -1, -1, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1], #[0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1], #[0, 0, 0, 0, 0,
   0, 0, 0, 0, 1, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The cut with sign pattern `s`, and the switching of the constant vector. -/
def cut5 (s : Nat) : Array Int :=
  #[1] ++ (((List.range 5).flatMap fun j => (List.range j).map fun i =>
    if s.testBit i == s.testBit j then (1 : Int) else -1)).toArray

def third5 (s : Nat) : Array Int :=
  #[3] ++ (((List.range 5).flatMap fun j => (List.range j).map fun i =>
    if s.testBit i == s.testBit j then (-1 : Int) else 1)).toArray

def rows5 : List Row := (front5 ++ rest5).map enc

def known5 : List Mask :=
  ((List.range 16).map fun s => zeros (cut5 s) rows5 0 ⟨0, 0, 0⟩) ++
    (List.range 16).map fun s => zeros (third5 s) rows5 0 ⟨0, 0, 0⟩

def check5 : Bool :=
  match rays (front5.map enc) (rest5.map enc) duals5 with
  | some l => l.all fun v => known5.any (v.z == ·)
  | none => false

end NineSites.Topo
