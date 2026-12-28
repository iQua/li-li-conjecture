import SubcubicSchedule
import SixAmounts

/-!
The price of an edge is the distance between its two site labels on the
15-site graph. A single 15-point metric suffices for both graph sizes.
The upper bound permits arbitrary nonnegative path weights. The matching
packing uses natural weights in units of 1/56.
-/

namespace Subcubic

open SixRouting

abbrev Packet (W : Type) := W × List Nat
abbrev Entry (W : Type) := Link × W

def ends (p : List Nat) : Link := (p.headD 0, p.getLast?.getD 0)

def hopsFrom (a : Nat) : List Nat → List Link
  | [] => []
  | b :: xs => Net.key (a,b) :: hopsFrom b xs

def hops : List Nat → List Link
  | [] => []
  | a :: xs => hopsFrom a xs

def orders {W : Type} (ps : List (Packet W)) : List (Entry W) :=
  ps.map fun p => (ends p.2,p.1)

def uses {W : Type} (ps : List (Packet W)) : List (Entry W) :=
  ps.flatMap fun p => (hops p.2).map fun e => (e,p.1)

/-- The metric is a function of absolute displacement, with step prices
1, 2 and 2 for displacements 1, 4 and 6. -/
def metric (a b : Nat) : Nat :=
  match max a b - min a b with
  | 0 => 0
  | 1 => 1
  | 2 | 4 | 6 => 2
  | 3 | 5 | 7 => 3
  | 8 | 10 | 12 => 4
  | 9 | 11 | 13 => 5
  | _ => 6

theorem metric_triangle (a b c : Nat) (ha : a < 15) (hb : b < 15) (hc : c < 15) :
    metric a c ≤ metric a b + metric b c := by
  have check : ∀ i j k : Fin 15, metric i k ≤ metric i j + metric j k := by
    decide +kernel
  exact check ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩

namespace Net

def physical (g : Net) : List Link := g.wires.map key

def site (g : Net) (u : Nat) := (g.node u).site

def price (g : Net) (e : Link) := metric (g.site e.1) (g.site e.2)

def totals (g : Net) (ds : List Link) := (ds.map g.price).sum

def adjacent (g : Net) (a b : Nat) :=
  a < g.size && b < g.size && (g.incoming a b || g.incoming b a)

def walkFrom (g : Net) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: xs => g.adjacent a b && g.walkFrom b xs

def legal (g : Net) (p : List Nat) : Bool :=
  g.demand.contains (ends p) &&
  match p with
  | [] => false
  | a :: xs => g.walkFrom a xs

def dual (g : Net) (scale : Nat) : Bool :=
  (g.vertices.all fun u => g.site u < 15) &&
  (g.demand.all fun e => g.demand.count e == 1) &&
  g.totals g.demand == 28*scale && g.totals g.physical == 27*scale

end Net
end Subcubic
