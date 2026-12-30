import SixModel

/-! Path certificates for the six-fan network. Multiply by d to obtain integer
masses for a unit flow. The physical edge budgets are in units of 1/83.
Each undirected edge is charged once for every traversal in either direction.
The coded triangle has its own checked binary circuit. -/
namespace SixFans
open ThreeFans

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

structure Allocation where
  a : Nat
  b : Nat
  num : Nat
  den : Nat
  d : Nat
  paths : List (Shipment Nat)
  coded : Bool

def codeVol (R : Allocation) (i : Nat) : Nat :=
  if R.coded then R.d * (trianglePairs.toList.map pair).count (pair (supply.demand i))
  else 0

def codeLoad (R : Allocation) (e : Edge) : Nat :=
  if R.coded then R.d * ((triangleLinks.filter fun f => edgeKey f == edgeKey e).map Edge.cap).sum
  else 0

def delivered (R : Allocation) (i : Nat) :=
  (R.paths.map fun p => if i = p.k then p.mass else 0).sum + codeVol R i

def load (R : Allocation) (e : Edge) :=
  (R.paths.map fun p => (p.trace supply).count (edgeKey e) * p.mass).sum + codeLoad R e

def pathOK (p : Shipment Nat) :=
  p.valid supply && decide (0 < p.mass ∧ p.tail.length ≤ 4 ∧ p.tail.length = supply.price p.k)

def deliveryOK (R : Allocation) (i : Nat) :=
  decide (delivered R i * R.b * R.den = R.d * wt R.a R.b i * R.num)

def loadOK (R : Allocation) (e : Edge) :=
  decide (83 * load R e ≤ R.d * e.cap)

structure Checked (R : Allocation) : Prop where
  positive : 0 < R.d ∧ 0 < R.den ∧ 0 < R.b ∧ R.a ≤ R.b
  paths : R.paths.all pathOK = true
  delivery : supply.ids.all (deliveryOK R) = true
  budget : supply.links.all (loadOK R) = true

theorem endpoint (R : Allocation) (h : Checked R) (i : Nat) (hi : i < 168) :
    delivered R i * R.b * R.den = R.d * wt R.a R.b i * R.num :=
  of_decide_eq_true (List.all_eq_true.mp h.delivery i (List.mem_range.mpr hi))

theorem capacity (R : Allocation) (h : Checked R) (e : Edge) (he : e ∈ supply.links) :
    83 * load R e ≤ R.d * e.cap :=
  of_decide_eq_true (List.all_eq_true.mp h.budget e he)

theorem legal (R : Allocation) (h : Checked R) (p : Shipment Nat) (hp : p ∈ R.paths) :
    p.valid supply = true ∧ 0 < p.mass ∧ p.tail.length ≤ 4 ∧ p.tail.length = supply.price p.k := by
  have a := List.all_eq_true.mp h.paths p hp
  simpa only [pathOK, Bool.and_eq_true, decide_eq_true_eq] using a

/-- Each coded input is a demanded pair, and every transmission stays
on the physical supply. Only the local circuit has free decoding gates. -/
theorem subgraph :
    (trianglePairs.toList.map pair).Nodup ∧
    (trianglePairs.toList.all fun d => decide (pair d ∈ specifiedPairs)) = true ∧
    (triangleLinks.all fun e => decide (edgeKey e ∈ supply.keyList)) = true ∧
    triangle.keyList.Nodup := by decide +kernel

def low : Allocation := ⟨0,1,663,664,flow0Unit,flow0,false⟩
def sameA : Allocation := ⟨1,13,663,664,flowAUnit,flowA,false⟩
def sameB : Allocation := ⟨12,13,663,664,flowBUnit,flowB,false⟩
def high : Allocation := ⟨1,1,51,52,flow1Unit,flow1,false⟩
def coded0 : Allocation := ⟨0,1,1,1,mix0Unit,mix0,true⟩
def codedA : Allocation := ⟨1,13,1,1,mixAUnit,mixA,true⟩
def codedLast : Allocation := ⟨11,12,1,1,mixLastUnit,mixLast,true⟩

theorem finiteCounts :
    mixAUnit = 572 ∧ triangle.batches = 1990 ∧
    663*(1990+3) + 1 = 664*1990 ∧ 600*663*83 = 49725*664 ∧
    51*13 = 663 ∧ 114*83-75 = 9387 ∧ 12*143 = 11*156 := by decide +kernel

#print axioms endpoint
#print axioms capacity
#print axioms subgraph
end SixFans
