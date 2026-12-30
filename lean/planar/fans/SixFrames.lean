import SixRoutes
import HybridSignal

/-!
Turn integer path certificates into batches on the 83-fold supply graph.
The circuit uses the second triangle. Its input labels are embedded in
the 168 demands, and all its physical uses are charged on that same graph.
-/

namespace SixFans
open ThreeFans

set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

def labels : List Nat :=
  [78,79,81,82,84,85,87,88,90,91,93,94,96,97,98,99,100,101,102,103,
   105,104,108,107,111,110,114,113,117,116,120,119,122,123,124,125,126,127,128,129,
   130,131,133,134,136,137,139,140,142,143,145,146,148,149,150,151,152,153,154,155]

def amplify (t : Nat) (p : Shipment Nat) : Shipment Nat := {p with mass := t * p.mass}

def schedule (R : Allocation) (t m : Nat) : Plan where
  net := supply
  circuit := triangle
  routes := R.paths.map (amplify t)
  owners := labels
  copies := if R.coded then t * R.d else 0
  rounds := m

def first := schedule codedA 83 572
def second := schedule sameB 1 16

theorem label_counts :
    (supply.ids.all fun i => decide (labels.count i =
      (trianglePairs.toList.map pair).count (pair (supply.demand i)))) = true := by decide +kernel

theorem wire_counts :
    (supply.links.all fun e => decide (first.wires.count (edgeKey e) =
      ((triangleLinks.filter fun f => edgeKey f == edgeKey e).map Edge.cap).sum)) = true := by
  decide +kernel

theorem sum_mul {A : Type} (xs : List A) (f : A → Nat) (t : Nat) :
    (xs.map fun x => t * f x).sum = t * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem batch_volume (R : Allocation) (t m i : Nat) (hi : i ∈ supply.ids) :
    (schedule R t m).delivered i = t * delivered R i := by
  have h := of_decide_eq_true (List.all_eq_true.mp label_counts i hi)
  have a : ((schedule R t m).rawBits i).sum =
      t * (R.paths.map fun p => if i = p.k then p.mass else 0).sum := by
    rw [← sum_mul]
    simp only [Plan.rawBits, schedule, List.map_map, Function.comp_def, amplify]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    change (if i = p.k then t * p.mass else 0) = t * (if i = p.k then p.mass else 0)
    by_cases hi : i = p.k <;> simp [hi]
  rw [Plan.delivered, delivered, Nat.mul_add, a]
  change _ + labels.count i * (if R.coded then t * R.d else 0) = _
  rw [h, codeVol]
  split <;> simp [Nat.mul_comm, Nat.mul_assoc]

theorem batch_load (R : Allocation) (t m : Nat) (e : Edge) (he : e ∈ supply.links) :
    (schedule R t m).load (edgeKey e) = t * load R e := by
  have h := of_decide_eq_true (List.all_eq_true.mp wire_counts e he)
  have a : ((schedule R t m).rawWidths (edgeKey e)).sum =
      t * (R.paths.map fun p => (p.trace supply).count (edgeKey e) * p.mass).sum := by
    rw [← sum_mul]
    simp only [Plan.rawWidths, schedule, List.map_map, Function.comp_def, amplify, Shipment.trace,
      Nat.mul_left_comm t]
  rw [Plan.load, load, Nat.mul_add, a]
  change _ + first.wires.count (edgeKey e) * (if R.coded then t * R.d else 0) = _
  rw [h, codeLoad]
  split <;> simp [Nat.mul_comm, Nat.mul_assoc]

theorem scheduled (R : Allocation) (h : Checked R) (t m : Nat) (hm : t * R.d = m * 83) :
    (schedule R t m).Ready where
  code := circuitOK
  width := by change labels.length = triangle.inputs; decide +kernel
  ends := by change triangle.ids.all first.sameEnds = true; decide +kernel
  subgraph := by
    change first.wires.all (fun k => decide (k ∈ supply.keyList)) = true
    decide +kernel
  walks := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have good := legal R h q hq
    exact ⟨good.1, good.2.2.1⟩
  budget := by
    intro e he
    rw [batch_load R t m e he]
    have hle := Nat.mul_le_mul_left t (capacity R h e he)
    rw [Nat.mul_left_comm t 83, ← Nat.mul_assoc t R.d, hm,
      Nat.mul_comm m 83, Nat.mul_assoc 83] at hle
    exact Nat.le_of_mul_le_mul_left hle (by decide)

theorem first_ready : first.Ready := scheduled _ batchA _ _ (by decide)
theorem second_ready : second.Ready := scheduled _ routeB _ _ (by decide)

theorem first_bits (i : Nat) (hi : i ∈ supply.ids) :
    first.delivered i = wt 1 13 i * 3652 := by
  rw [first, batch_volume _ _ _ i hi]
  have h := endpoint codedA batchA i (List.mem_range.mp hi)
  change delivered codedA i * 13 * 1 = 572 * wt 1 13 i * 1 at h
  omega

theorem second_bits (i : Nat) (hi : i ∈ supply.ids) :
    second.delivered i = wt 12 13 i * 102 := by
  rw [second, batch_volume _ _ _ i hi]
  have h := endpoint sameB routeB i (List.mem_range.mp hi)
  change delivered sameB i * 13 * 664 = 1328 * wt 12 13 i * 663 at h
  omega

#print axioms first_ready
#print axioms second_ready
#print axioms first_bits
#print axioms second_bits

end SixFans
