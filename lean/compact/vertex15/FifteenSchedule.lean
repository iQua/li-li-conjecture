import Lean
namespace FifteenSchedule
def vertices : List Nat := List.range 15
def wires : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (10, 14), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14)]
def sessions : List (Nat × Nat) := [(0, 14), (0, 11), (1, 12), (2, 13), (3, 14), (0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14)]
def heights : List Nat := List.range 15
def height (v : Nat) := heights[v]?.getD 0
def key (w : Nat × Nat) : Nat × Nat := (min w.1 w.2, max w.1 w.2)

def physical : List (Nat × Nat) := wires.map key

/-- The defining rule: a step of size 1, 4 or 6 from site v is the edge
(v, v+d) if v + d ≤ 14 and the demand from v + d - 15 to v otherwise. -/
def ruleEdges : List (Nat × Nat) :=
  [1, 4, 6].flatMap (fun d => (List.range 15).filterMap
    (fun v => if v + d ≤ 14 then some (v, v + d) else none))
def ruleDemands : List (Nat × Nat) :=
  [1, 4, 6].flatMap (fun d => (List.range 15).filterMap
    (fun v => if 15 ≤ v + d then some (v + d - 15, v) else none))

theorem instance_from_rule : wires = ruleEdges ∧ sessions = ruleDemands := by decide

theorem edge_inventory :
  vertices.length = 15 ∧ physical.length = 34 ∧ sessions.length = 11 ∧
  vertices.Nodup ∧ physical.Nodup ∧ sessions.Nodup ∧
  physical.all (fun w => vertices.contains w.1 && vertices.contains w.2 && (w.1 < w.2)) = true ∧
  sessions.all (fun w => vertices.contains w.1 && vertices.contains w.2 && (w.1 != w.2)) = true ∧
  (wires.map key).Nodup ∧
  (wires.map key).all physical.contains = true ∧
  physical.all (wires.map key).contains = true := by decide

/-- A subdivision of K_(3,3): branch sides {8,10,13} and {9,12,14}, nine
paths whose consecutive sites are physical edges, with interiors disjoint from
each other and from the branch sites. -/
def k33Left : List Nat := [8, 10, 13]
def k33Right : List Nat := [9, 12, 14]
def k33Paths : List (List Nat) := [[8, 9], [8, 12], [8, 14], [10, 9], [10, 11, 12], [10, 14], [13, 9], [13, 12], [13, 14]]
def interior (p : List Nat) : List Nat := (p.drop 1).dropLast
def isEdge (a b : Nat) : Bool := physical.contains (key (a, b))
def pathOk : List Nat → Bool
  | a :: b :: rest => isEdge a b && pathOk (b :: rest)
  | _ => true

theorem k33_subdivision :
    (k33Left ++ k33Right).Nodup ∧
    (k33Left.flatMap (fun x => k33Right.map (fun y => (x, y)))) =
      k33Paths.map (fun p => (p.headD 0, p.getLastD 0)) ∧
    k33Paths.all pathOk = true ∧
    (k33Paths.flatMap interior).Nodup ∧
    (k33Paths.flatMap interior).all (fun v => !(k33Left ++ k33Right).contains v) = true := by
  decide

theorem height_inventory :
  wires.all (fun w => height w.1 < height w.2) = true ∧
  vertices.all (fun v => height v ≤ 14) = true := by decide

theorem demand_timing :
  sessions.all (fun w => height w.1 < height w.2 ∧ height w.2 ≤ 14) = true := by decide

def batches : Nat := 379
def lastHeight : Nat := 14
def nRounds : Nat := 2 * (batches + lastHeight)
def nBits : Nat := 2 * batches
/-- Site v handles batch b in frame b + v; bit i of a symbol uses round 2(b+v)+i. -/
def bitRound (batch source subbit : Nat) : Nat := 2 * (batch + height source) + subbit

theorem round_in_range (b v bit : Nat) (hb : b < batches) (hh : height v ≤ lastHeight)
    (hs : bit < 2) : bitRound b v bit < nRounds := by
  unfold bitRound nRounds at *
  omega

theorem receipts_before_outgoing (b u v i j : Nat) (h : height u < height v)
    (hi : i < 2) (hj : j < 2) : bitRound b u i < bitRound b v j := by
  unfold bitRound
  omega

theorem capacity_per_oriented_wire (b b' v i j : Nat)
    (hi : i < 2) (hj : j < 2) (h : bitRound b v i = bitRound b' v j) :
    b = b' ∧ i = j := by
  unfold bitRound at h
  omega

theorem finite_strict_arithmetic : nBits = 758 ∧ nRounds = 786 ∧
    27 * nRounds < 28 * nBits ∧ 28 * nBits - 27 * nRounds = 2 := by decide

theorem key_inj_of_wire (a b : Nat × Nat) (ha : a ∈ wires) (hb : b ∈ wires)
    (hk : key a = key b) : a = b := by
  have hra := List.all_eq_true.mp height_inventory.1 a ha
  have hrb := List.all_eq_true.mp height_inventory.1 b hb
  have hA : height a.1 < height a.2 := by simpa using hra
  have hB : height b.1 < height b.2 := by simpa using hrb
  have hmin := congrArg Prod.fst hk
  have hmax := congrArg Prod.snd hk
  change min a.1 a.2 = min b.1 b.2 at hmin
  change max a.1 a.2 = max b.1 b.2 at hmax
  by_cases h1 : a.1 ≤ a.2 <;> by_cases h2 : b.1 ≤ b.2
  · exact Prod.ext (by omega) (by omega)
  · have hp : a.1 = b.2 := by omega
    have hq : a.2 = b.1 := by omega
    rw [hp,hq] at hA
    omega
  · have hp : a.1 = b.2 := by omega
    have hq : a.2 = b.1 := by omega
    rw [hp,hq] at hA
    omega
  · exact Prod.ext (by omega) (by omega)

theorem shared_edge_capacity (a b : Nat × Nat) (x y i j : Nat)
    (ha : a ∈ wires) (hb : b ∈ wires) (hi : i < 2) (hj : j < 2)
    (sameEdge : key a = key b) (sameRound : bitRound x a.1 i = bitRound y b.1 j) :
    a = b ∧ x = y ∧ i = j := by
  have he := key_inj_of_wire a b ha hb sameEdge
  subst b
  exact ⟨rfl, capacity_per_oriented_wire x y a.1 i j hi hj sameRound⟩

theorem all_wire_receipts_are_causal (b : Nat) (w z : Nat × Nat)
    (hw : w ∈ wires) (joins : w.2 = z.1) (i j : Fin 2) :
    bitRound b w.1 i < bitRound b z.1 j := by
  have h := List.all_eq_true.mp height_inventory.1 w hw
  have h' : height w.1 < height w.2 := by simpa using h
  rw [joins] at h'
  exact receipts_before_outgoing b w.1 z.1 i j h' i.isLt j.isLt

theorem every_send_in_range (b : Fin batches) (w : Nat × Nat) (hw : w ∈ wires) (i : Fin 2) :
    bitRound b w.1 i < nRounds := by
  have h : wires.all (fun q => decide (height q.1 ≤ lastHeight)) = true := by decide
  have hw' : height w.1 ≤ lastHeight := by
    simpa using List.all_eq_true.mp h w hw
  exact round_in_range b w.1 i b.isLt hw' i.isLt

theorem every_delivery_in_range (b : Fin batches) (d : Nat × Nat)
    (hd : d ∈ sessions) (i : Fin 2) : bitRound b d.2 i < nRounds := by
  have h : sessions.all (fun q => decide (height q.2 ≤ lastHeight)) = true := by decide
  have hd' : height d.2 ≤ lastHeight := by
    simpa using List.all_eq_true.mp h d hd
  exact round_in_range b d.2 i b.isLt hd' i.isLt

#print axioms instance_from_rule
#print axioms edge_inventory
#print axioms k33_subdivision
#print axioms shared_edge_capacity
#print axioms all_wire_receipts_are_causal
#print axioms finite_strict_arithmetic
end FifteenSchedule
