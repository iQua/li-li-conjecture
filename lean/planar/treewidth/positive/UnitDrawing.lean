import UnitBase

/-! Integer predicates for a simple straight-line supply drawing. -/

namespace ThreeFansUnit

variable (G : Network)

def pt (u : Nat) := G.coords.getD u (0,0)
def det (u v w : Nat) : Int :=
  ((pt G v).1 - (pt G u).1) * ((pt G w).2 - (pt G u).2) -
  ((pt G v).2 - (pt G u).2) * ((pt G w).1 - (pt G u).1)

def through (e : Edge) (w : Nat) : Bool :=
  decide (w ≠ e.u ∧ w ≠ e.v ∧ det G e.u e.v w = 0 ∧
    ((pt G w).1 - (pt G e.u).1) * ((pt G w).1 - (pt G e.v).1) ≤ 0 ∧
    ((pt G w).2 - (pt G e.u).2) * ((pt G w).2 - (pt G e.v).2) ≤ 0)

def straddles (e f : Edge) : Bool :=
  decide (det G e.u e.v f.u * det G e.u e.v f.v < 0)

def regular (e : Edge) : Bool :=
  decide (e.u < G.sites ∧ e.v < G.sites ∧ e.u ≠ e.v ∧ e.cap > 0)

/-- All potential obstructions to a straight-line drawing. The two
straddling tests are strict. A vertex in any other edge is tested
separately, covering touches and collinear overlaps. -/
structure DrawingChecks : Prop where
  size : G.coords.size = G.sites
  distinct : G.coords.toList.Nodup
  simple : (G.links.map edgeKey).Nodup
  proper : G.links.all (regular G) = true
  clear : (G.links.all fun e => (List.range G.sites).all fun w => !(through G e w)) = true
  separated : (G.links.all fun e => G.links.all fun f =>
    !(straddles G e f && straddles G f e)) = true

end ThreeFansUnit
