import Std

/-!
A link (u,v) is an undirected unit edge. Its order only records the direction
used by the code. Each vertex sends one frame on every outgoing edge. An
input to a local sum is a signed coordinate from one incoming frame.
-/

namespace Subcubic

abbrev Link := Nat × Nat

structure Tap where
  sender : Nat
  lane : Nat
  neg : Bool

/-- Positive and negative supports of one row on the 22 input coordinates.
The local rule, not these masks, specifies what a vertex may compute. -/
structure Row where
  pos : Nat
  neg : Nat
  taps : List Tap
  deriving Inhabited

structure Node where
  time : Nat
  site : Nat
  depth : Nat
  parent : Nat
  inputs : List Nat
  outputs : List Nat
  first : Row
  second : Row
  deriving Inhabited

/-- Balanced tables keep kernel lookups short even for the larger graph. -/
inductive Table where
  | leaf (v : Node)
  | fork (pivot : Nat) (left right : Table)

def Table.lookup (i : Nat) : Table → Node
  | .leaf a => a
  | .fork k l r => if i < k then l.lookup i else r.lookup i

structure Net where
  width : Nat
  size : Nat
  data : Table
  demand : List Link

namespace Net

def node (g : Net) (i : Nat) := g.data.lookup i

def row (g : Net) (v j : Nat) : Row :=
  if j == 0 then (g.node v).first else (g.node v).second

def vertices (g : Net) := List.range g.size

def wires (g : Net) : List Link :=
  g.vertices.flatMap fun v => (g.node v).inputs.map fun u => (u,v)

def terminals (g : Net) : List Nat :=
  g.demand.flatMap fun d => [d.1,d.2]

def incoming (g : Net) (u v : Nat) : Bool :=
  (v < g.size) && (g.node v).inputs.contains u

theorem mem_wires (g : Net) (u v : Nat) :
    (u,v) ∈ g.wires ↔ g.incoming u v = true := by
  simp [wires, vertices, incoming, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_,ha,_,hb,rfl,rfl⟩; exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩; exact ⟨_,ha,_,hb,rfl,rfl⟩

def height (g : Net) (u : Nat) := (g.node u).time

def isSource (g : Net) (v : Nat) : Bool :=
  g.demand.any fun d => d.1 == v

/-- Check both directions of the adjacency lists. All code wires go forward
in time. The two lists are disjoint and neither contains repeated neighbors. -/
def vertexOK (g : Net) (v : Nat) : Bool :=
  let a := g.node v
  let neighbors := a.inputs ++ a.outputs
  decide neighbors.Nodup &&
  (neighbors.length == if g.terminals.contains v then 1 else 3) &&
  (a.inputs.isEmpty == g.isSource v) &&
  (a.outputs.isEmpty == g.demand.any fun d => d.2 == v) &&
  (a.inputs.all fun u =>
    u < g.size && (g.node u).outputs.contains v && g.height u < g.height v) &&
  (a.outputs.all fun w => g.incoming v w) &&
  (if v == 0 then a.depth == 0 else
   neighbors.contains a.parent && (g.node a.parent).depth < a.depth)

def geometry (g : Net) : Bool :=
  decide g.terminals.Nodup &&
  (g.terminals.all (· < g.size)) &&
  (g.vertices.all g.vertexOK)

/-- The executable inventory test also gives a path from every vertex to 0. -/
inductive Reach (g : Net) : Nat → Prop where
  | root : Reach g 0
  | step {u v} : Reach g u → ((u,v) ∈ g.wires ∨ (v,u) ∈ g.wires) → Reach g v

theorem connected {g : Net} (ok : g.geometry = true) (v : Nat) (hv : v < g.size) :
    Reach g v := by
  have geom := ok
  simp only [geometry, Bool.and_eq_true] at geom
  have all : ∀ u ∈ g.vertices, g.vertexOK u = true :=
    List.all_eq_true.mp geom.2
  have inv := all v (List.mem_range.mpr hv)
  simp only [vertexOK, Bool.and_eq_true] at inv
  by_cases hz : v = 0
  · subst v; exact .root
  have pair := inv.2
  simp only [if_neg (show ¬(v == 0) = true by simpa using hz), Bool.and_eq_true,
    List.contains_iff, List.mem_append] at pair
  let u := (g.node v).parent
  have hp : u < g.size ∧ ((u,v) ∈ g.wires ∨ (v,u) ∈ g.wires) := by
    rcases pair.1 with h|h
    · have hin := List.all_eq_true.mp inv.1.1.2 _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      exact ⟨hin.1.1, Or.inl ((mem_wires ..).mpr (by simp [incoming,hv,u,h]))⟩
    · have hout := List.all_eq_true.mp inv.1.2 _ h
      have lt := hout
      simp only [incoming, Bool.and_eq_true, decide_eq_true_eq] at lt
      exact ⟨lt.1,
        Or.inr ((mem_wires ..).mpr hout)⟩
  exact .step (connected ok u hp.1) hp.2
termination_by (g.node v).depth
decreasing_by
  simp [hz] at pair
  exact pair.2

end Net
end Subcubic
