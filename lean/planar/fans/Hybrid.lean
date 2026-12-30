import FrameSlots
import Xor
import Matching

/-!
One batch consists of independent streams routed along walks, together
with parallel copies of a four-stage binary circuit. A physical edge
gets one list of reservations shared by both orientations. Durations
and block sizes are integers, including when a block is empty.
-/

namespace ThreeFans

structure Plan where
  net : Network
  circuit : Network
  routes : List (Shipment Nat)
  owners : List Nat
  copies : Nat
  rounds : Nat

namespace Plan
open Blocks

variable (P : Plan)

def row (i : Nat) : Shipment Nat := P.routes.getD i ⟨0, [], 0⟩
def owner (i : Nat) := P.owners.getD i 0
def gate (j : Nat) := atLabel P.circuit.program (P.circuit.inputs+j)
def wires := (List.range P.circuit.slots).map fun j => wireKey (P.gate j)

def rawWidths (k : Port) :=
  P.routes.map fun p => (p.trace P.net).count k * p.mass

def byHop (i : Nat) (k : Port) :=
  ((P.row i).trace P.net).map fun e => if e = k then (P.row i).mass else 0

def byGate (k : Port) :=
  P.wires.map fun e => if e = k then P.copies else 0

def load (k : Port) := (P.rawWidths k).sum + P.wires.count k * P.copies

def rawBits (i : Nat) :=
  P.routes.map fun p => if i = p.k then p.mass else 0

def codedBits (i : Nat) :=
  P.owners.map fun j => if j = i then P.copies else 0

def delivered (i : Nat) := (P.rawBits i).sum + P.owners.count i * P.copies

def sameEnds (i : Nat) : Bool :=
  let d := P.net.demand (P.owner i)
  let c := P.circuit.demand i
  decide (P.owner i < P.net.inputs ∧ c.src = d.src ∧ c.dst = d.dst)

structure Ready : Prop where
  code : CodeChecks P.circuit
  width : P.owners.length = P.circuit.inputs
  ends : P.circuit.ids.all P.sameEnds = true
  subgraph : P.wires.all (fun k => decide (k ∈ P.net.keyList)) = true
  walks : ∀ p ∈ P.routes, p.valid P.net = true ∧ p.tail.length ≤ 4
  budget : ∀ e ∈ P.net.links, P.load (edgeKey e) ≤ P.rounds * e.cap

/-- A transmission is determined before any input is read. The last
coordinate selects a bit of a raw stream or a copy of the circuit. -/
inductive Use
  | hop (row step bit : Nat)
  | send (wire copy : Nat)

def active : Use → Prop
  | .hop i j a => i < P.routes.length ∧ j < (P.row i).tail.length ∧ a < (P.row i).mass
  | .send j a => j < P.circuit.slots ∧ a < P.copies

def vertex (i j : Nat) :=
  let p := P.row i
  ((P.net.demand p.k).src :: p.tail).getD j 0

def sender : Use → Nat
  | .hop i j _ => P.vertex i j
  | .send j _ => (P.gate j).src

def receiver : Use → Nat
  | .hop i j _ => P.vertex i (j+1)
  | .send j _ => (P.gate j).dst

def key (u : Use) := port (P.sender u) (P.receiver u)

def stage : Use → Nat
  | .hop _ j _ => j+1
  | .send j _ => (P.gate j).stage

def reserve (k : Port) : Use → Nat
  | .hop i j a => pos (P.rawWidths k) i (pos (P.byHop i k) j a)
  | .send j a => (P.rawWidths k).sum + pos (P.byGate k) j a

theorem hop_length (u : Nat) (vs : List Nat) : (Network.hops u vs).length = vs.length := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp [Network.hops, ih]

theorem hop_port (u : Nat) (vs : List Nat) (j : Nat) (hj : j < vs.length) :
    (Network.hops u vs).getD j (0,0) =
    port ((u :: vs).getD j 0) ((u :: vs).getD (j+1) 0) := by
  induction vs generalizing u j with
  | nil => simp at hj
  | cons v vs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Network.hops, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact ih v j (by simpa using hj)

theorem wire_at {j : Nat} (hj : j < P.circuit.slots) :
    P.wires.getD j (0,0) = wireKey (P.gate j) := by
  simp only [wires, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

theorem hop_space {i j a : Nat} {k : Port}
    (hu : P.active (.hop i j a)) (hk : P.key (.hop i j a) = k) :
    a < (P.byHop i k).getD j 0 ∧
    pos (P.byHop i k) j a < (P.rawWidths k).getD i 0 := by
  obtain ⟨hi, hj, ha⟩ := hu
  have n : j < ((P.row i).trace P.net).length := by
    rw [Shipment.trace, hop_length]; exact hj
  have h : a < (P.byHop i k).getD j 0 := by
    unfold byHop
    rw [width _ _ n (0,0), ite_eq_left]
    · exact ha
    · rw [Shipment.trace, hop_port _ _ _ hj]; exact hk
  refine ⟨h, ?_⟩
  have b := bound h
  rw [byHop, count_width] at b
  unfold rawWidths
  rw [width _ _ hi ⟨0, [], 0⟩]
  exact b

theorem gate_space {j a : Nat} {k : Port}
    (hu : P.active (.send j a)) (hk : P.key (.send j a) = k) :
    a < (P.byGate k).getD j 0 := by
  obtain ⟨hj, ha⟩ := hu
  have n : j < P.wires.length := by simpa [wires] using hj
  rw [byGate, width _ _ n (0,0), wire_at P hj, ite_eq_left]
  · exact ha
  · exact hk

end Plan
end ThreeFans
