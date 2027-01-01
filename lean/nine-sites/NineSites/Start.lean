import NineSites.Remove

set_option autoImplicit false

/-! Core Lean only: the first point is a cut, and point `i` lies outside the removed orbits, since
its number of tight rows differs. -/
namespace NineSites.Topo

/-- The cut and the eight points whose orbits are removed. -/
def removedIds : List Nat := [191, 190, 11, 10, 9, 2, 3, 1, 0]

def startOk (data : Array (Array Int)) (i : Nat) : Bool :=
  data.getD 0 #[] == Array.replicate 37 1 && Nat.blt 191 data.size && Nat.blt i data.size &&
    !removedIds.contains i && removedIds.all fun j =>
      (tightRows (data.getD i #[])).length != (tightRows (data.getD j #[])).length

end NineSites.Topo
