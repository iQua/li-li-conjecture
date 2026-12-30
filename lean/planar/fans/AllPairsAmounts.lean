import AllPairsPaths
import EdgeSums
import Hybrid

/-!
Two allocations on the same 702 requests. The first divides 9240 bits
equally over the shortest paths in two rounds. In the second, a portion
of the flow on the 60 circuit demands is replaced by parallel copies of
the code. All path multiplicities are retained, including zero remainders.
-/

namespace ThreeFans.AllPairs
open EdgeSums

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

/-- The rows of the 60-demand packing indexed by their all-pairs labels. -/
def debits : List (Nat × List (List Nat × Nat)) := [
  (192,[([1,0,10,11],444),([1,0,12,11],10)]),
  (218,[([1,0,12,11],454)]),
  (244,[([1,0,12,11],454)]),
  (194,[([1,0,12,13],454)]),
  (220,[([1,0,12,13],454)]),
  (455,[([6,0,12,13],454)]),
  (200,[([1,23,20,19],19),([1,25,18,19],4),([1,0,18,19],431)]),
  (226,[([1,0,18,19],13),([1,0,20,19],441)]),
  (252,[([1,0,20,19],454)]),
  (202,[([1,0,20,21],454)]),
  (228,[([1,24,20,21],19),([1,26,22,21],4),([1,0,20,21],431)]),
  (462,[([6,0,20,21],454)]),
  (188,[([4,8,6],86),([1,8,6],129),([4,5,6],8),([1,0,6],187),([2,0,6],44)]),
  (210,[([4,7,2],86),([1,7,2],129),([4,3,2],8),([1,0,2],187),([4,0,2],44)]),
  (238,[([2,0,4],454)]),
  (446,[([1,0,4],454)]),
  (94,[([2,0,1,17],444),([4,0,1,17],10)]),
  (138,[([4,0,2,9],454)]),
  (92,[([4,0,1,15],454)]),
  (145,[([4,0,1,16],454)]),
  (393,[([1,7,4,3],19),([1,9,2,3],4),([1,0,4,3],431)]),
  (419,[([1,0,4,3],454)]),
  (445,[([1,0,4,3],454)]),
  (395,[([1,0,4,5],454)]),
  (421,[([1,8,4,5],19),([1,17,6,5],4),([1,0,4,5],431)]),
  (655,[([14,0,4,5],454)]),
  (408,[([1,0,20,19],454)]),
  (434,[([1,0,20,19],454)]),
  (460,[([1,0,20,19],454)]),
  (410,[([1,0,20,21],187),([10,0,20,21],241),([12,0,20,21],26)]),
  (436,[([1,0,20,21],187),([12,0,20,21],257),([14,0,20,21],10)]),
  (671,[([14,0,20,21],454)]),
  (404,[([12,16,14],86),([1,16,14],129),([12,13,14],8),([12,0,14],231)]),
  (426,[([12,15,10],86),([1,15,10],129),([12,11,10],8),([14,0,10],231)]),
  (454,[([10,0,12],454)]),
  (662,[([1,0,12],454)]),
  (310,[([12,0,1,25],454)]),
  (354,[([12,0,10,17],454)]),
  (308,[([12,0,1,23],454)]),
  (361,[([12,0,1,24],454)]),
  (601,[([1,0,4,3],454)]),
  (627,[([1,0,4,3],454)]),
  (653,[([1,0,4,3],454)]),
  (603,[([1,0,4,5],454)]),
  (629,[([1,0,4,5],454)]),
  (681,[([1,0,4,5],10),([1,0,6,5],444)]),
  (609,[([1,15,12,11],19),([1,17,10,11],4),([1,0,12,11],431)]),
  (635,[([1,0,12,11],454)]),
  (661,[([1,0,12,11],454)]),
  (611,[([1,0,12,13],187),([18,0,12,13],241),([20,0,12,13],26)]),
  (637,[([1,16,12,13],19),([1,25,14,13],4),([1,0,12,13],164),([20,0,12,13],257),([22,0,12,13],10)]),
  (689,[([1,0,12,13],10),([1,0,14,13],444)]),
  (620,[([20,24,22],86),([1,24,22],129),([20,21,22],8),([20,0,22],231)]),
  (642,[([20,23,18],86),([1,23,18],129),([20,19,18],8),([22,0,18],231)]),
  (670,[([18,0,20],454)]),
  (696,[([22,0,20],454)]),
  (519,[([20,0,22,26],454)]),
  (570,[([20,0,18,25],454)]),
  (501,[([20,0,2,7],197),([20,0,4,7],257)]),
  (554,[([20,0,4,8],10),([22,0,4,8],203),([22,0,6,8],241)])]

theorem debit_table :
    debits = Joined.data.ids.map (fun k => (owner.getD k 0,
      (Joined.matching.filter fun p => p.k == k).map fun p => (p.tail,p.mass))) := by
  decide +kernel

def old (i : Nat) (vs : List Nat) :=
  (((debits.lookup i).getD []).lookup vs).getD 0

def amount (mix : Bool) (i : Nat) (vs : List Nat) : Nat :=
  if mix then batch * scale / (paths i).length - (copies / 454) * old i vs
  else 2 * scale / (paths i).length

def group (mix : Bool) (i : Nat) : List (Shipment Nat) :=
  (paths i).map fun vs => ⟨i, vs, amount mix i vs⟩

def routes (mix : Bool) := graph.ids.flatMap (group mix)

def plan : Plan where
  net := graph
  circuit := Joined.data
  routes := routes true
  owners := owner.toList
  copies := copies
  rounds := frames

def coefficient (e : Edge) :=
  ((Joined.links.find? (fun f => edgeKey f == edgeKey e)).getD default).cap

def target (mix : Bool) (e : Edge) :=
  if mix then batch * e.cap - (27 * scale + copies) * coefficient e
  else 2 * e.cap

def coin (k : Port) := 1 <<< (44 * graph.keyList.idxOf k)

theorem digits : Represents graph coin := by
  have h : (graph.keyList.all fun k => decide
      (coin k = pack graph.links (fun e => if k = edgeKey e then 1 else 0))) = true := by
    decide +kernel
  exact fun k hk => of_decide_eq_true (List.all_eq_true.mp h k hk)

def weight (mix : Bool) (i : Nat) :=
  ((paths i).map fun vs => amount mix i vs).sum

def account (mix : Bool) (i : Nat) :=
  ((paths i).map fun vs =>
    ((Network.hops (spec i).src vs).map coin).sum * amount mix i vs).sum

def deliveryTest (i : Nat) : Bool :=
  decide (weight true i + owner.toList.count i * copies = batch * scale) &&
    (paths i).all fun vs => decide
      (amount true i vs + (copies / 454) * old i vs = batch * scale / (paths i).length)

theorem targets (mix : Bool) : ∀ e ∈ graph.links, target mix e < radix := by
  have h : (graph.links.all fun e => decide (target mix e < radix)) = true := by
    cases mix <;> decide +kernel
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

theorem capacities :
    (graph.links.all fun e => decide
      (target true e + plan.wires.count (edgeKey e) * copies + 27 * scale * coefficient e =
          batch * e.cap ∧
       target true e + plan.wires.count (edgeKey e) * copies ≤ frames * e.cap)) = true := by
  decide +kernel

end ThreeFans.AllPairs
