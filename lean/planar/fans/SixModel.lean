import SixWitness
import Cut

/-! Independent specification of the 56-vertex graph, weighted price bound,
and two cut bounds. All finite reductions use the kernel. -/
namespace SixFans
open ThreeFans

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

/-- A B C D L R U V Y correspond to 0 through 8. -/
def site (i a : Nat) : Nat := 2 + 9*i + a

def fanEdges (i : Nat) : List (Nat × Nat × Nat) :=
  let v := site i
  [(1, v 0, 7), (1, v 1, 7), (1, v 4, 3), (1, v 5, 3),
   (0, v 6, 4), (0, v 7, 23), (0, v 8, 4),
   (v 0, v 6, 1), (v 0, v 7, 1), (v 1, v 7, 1), (v 1, v 8, 1),
   (v 2, v 6, 1), (v 2, v 7, 10), (v 3, v 7, 10), (v 3, v 8, 1),
   (v 4, v 6, 2), (v 5, v 8, 2)]

def specifiedLinks : List (Nat × Nat × Nat) :=
  (0,1,114*83-75) :: ((List.range 6).flatMap fanEdges).map
    fun e => (e.1, e.2.1, 83*e.2.2)

def targets (i : Nat) : List Nat :=
  let b := i/3*3
  ([b,b+1,b+2].filter (· != i)) ++ [(i+3)%6]

def paired (i j : Nat) : List (Nat × Nat) :=
  let v := site i
  let w := site j
  [(v 0,w 8), (v 1,w 6), (v 2,w 5), (v 5,w 7), (v 3,w 4), (v 4,w 7)]

def fanPairs (i : Nat) : List (Nat × Nat) :=
  let v := site i
  let w := site (3*(i/3)+(i+1)%3)
  let row := fun (x y : Nat) => (targets i).map fun j => (v x, site j y)
  row 0 2 ++ row 1 2 ++ row 4 2 ++ row 0 3 ++ row 1 3 ++ row 5 3 ++
  [(v 0,v 8), (v 1,v 6), (v 2,v 5), (v 5,v 7), (v 2,w 0),
   (v 3,v 4), (v 4,v 7), (v 3,w 1)]

def specifiedPairs : List (Nat × Nat) :=
  (List.range 6).flatMap fanPairs ++ paired 0 1 ++ paired 1 0

def supply : Network where
  sites := 56
  inputs := 168
  slots := 49725
  cost := 640
  batches := 0
  links := physicalLinks
  demands := sessions
  program := #[]
  coords := #[]
  potentials := levels
  matching := []

def triangle : Network where
  sites := 56
  inputs := 60
  slots := 227
  cost := 228
  batches := 1990
  links := triangleLinks
  demands := trianglePairs
  program := circuit
  coords := #[]
  potentials := #[]
  matching := []

def pair (d : Demand) : Nat × Nat := (d.src, d.dst)

/-- At theta=a/b this is the numerator of the demand in units of 1/b. -/
def wt (a b i : Nat) : Nat :=
  if i ≥ 156 then a
  else if pair (supply.demand i) ∈ (paired 0 0 ++ paired 1 1) then b-a else b

def bill (a b : Nat) : Nat :=
  (supply.ids.map fun i => supply.price i * wt a b i).sum

def single (v : Nat) : Bool := v == site 0 2
def chosen (v : Nat) : Bool := decide (2 ≤ v ∧ v ≤ 10)
def cutCost (inside : Nat → Bool) : Nat :=
  (physicalLinks.map fun e => if inside e.u == inside e.v then 0 else e.cap).sum

def outgoing (inside : Nat → Bool) (a b : Nat) : Nat :=
  (supply.ids.map fun i =>
    let d := supply.demand i
    if inside d.src && !(inside d.dst) then wt a b i else 0).sum

def incoming (inside : Nat → Bool) (a b : Nat) : Nat :=
  outgoing (fun v => !(inside v)) a b

def crossing (inside : Nat → Bool) (a b : Nat) : Nat :=
  outgoing inside a b + incoming inside a b

theorem shape :
    physicalLinks.length = 103 ∧ sessions.size = 168 ∧
    (physicalLinks.map fun e => (e.u,e.v,e.cap)).all (· ∈ specifiedLinks) = true ∧
    specifiedLinks.length = 103 ∧ sessions.toList.map pair = specifiedPairs ∧
    (sessions.toList.map pair).Nodup := by
  decide +kernel

theorem prices : supply.PriceChecks := by constructor <;> decide +kernel

theorem circuitOK : CodeChecks triangle := by constructor <;> decide +kernel

theorem decoder (x : Nat → Bool) (i : Nat) (hi : i < triangle.inputs) :
    value triangle x (triangle.outputs+i) = x i :=
  output_value triangle circuitOK x i hi

theorem budgets :
    bill 0 1 = 600 ∧ bill 1 13 = 7800 ∧ bill 12 13 = 7800 ∧ bill 1 1 = 600 ∧
    cutCost chosen = 51*83 ∧ crossing chosen 0 1 = 40 ∧ crossing chosen 1 1 = 52 ∧
    crossing chosen 1 13 = 532 ∧ crossing chosen 12 13 = 664 ∧
    crossing chosen 11 12 = 51*12 ∧
    cutCost single = 11*83 ∧ crossing single 1 13 = 11*13 ∧
    crossing single 12 13 = 11*13 := by decide +kernel

/-- Price every walk, even for unequal volumes. Each budget is measured in
units of u and each demand numerator in units of r. -/
theorem weighted_bound {W : Type} (L : Amounts W)
    (a b : Nat) (ps : List (Shipment W)) (r u : W)
    (hv : ∀ p ∈ ps, p.valid supply = true)
    (hd : ∀ i ∈ supply.ids, L.le (L.copies (wt a b i) r) (L.served ps i))
    (he : ∀ e ∈ supply.links, L.le (L.used supply ps (edgeKey e)) (L.copies e.cap u)) :
    L.le (L.copies (bill a b) r) (L.copies supply.slots u) := by
  have left : L.le (L.copies (bill a b) r)
      (L.total ps (fun p => L.copies (supply.price p.k) p.mass)) := by
    rw [bill, ← L.copies_sum, ← L.revenue supply prices ps hv]
    apply L.total_le
    intro i hi
    rw [← L.copies_mul]
    exact L.total_le _ _ _ (fun _ _ => hd i hi)
  have mid : L.le (L.total ps (fun p => L.copies (supply.price p.k) p.mass))
      (L.total ps (fun p => L.copies (p.trace supply).length p.mass)) := by
    apply L.total_le
    intro p hp
    exact L.copies_mono (supply.distance prices p.k p.tail (hv p hp)).2.2 p.mass
  apply L.trans left
  apply L.trans mid
  rw [← L.charges supply prices ps hv, Network.keyList, L.total_map, ← prices.capacity,
      ← L.copies_sum]
  exact L.total_le _ _ _ he

/-- With t rounds of the graph scaled by 83, suppose each thirteenth
of a stream has n independent bits. At theta=12/13, all binary two-way
zero-error protocols across the selected fan satisfy the following bound. -/
theorem cut_bound (n t : Nat)
    (p : Dialog (Fin (2^(outgoing chosen 12 13*n))) (Fin (2^(incoming chosen 12 13*n))))
    (h : ∀ x y, p.ok x y) (budget : p.depth ≤ cutCost chosen*t) :
    664*n ≤ 51*83*t := by
  have k := Nat.le_trans (p.converse h) budget
  rw [← Nat.add_mul] at k
  change crossing chosen 12 13 * n ≤ cutCost chosen * t at k
  have hc : crossing chosen 12 13 = 664 := by decide +kernel
  have he : cutCost chosen = 51*83 := by decide +kernel
  rwa [hc,he] at k

#print axioms shape
#print axioms decoder
#print axioms weighted_bound
#print axioms cut_bound
end SixFans
