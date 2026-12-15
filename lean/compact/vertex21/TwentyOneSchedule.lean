import Lean
namespace TwentyOneSchedule
def vertices : List Nat := List.range 21
def wires : List (Nat × Nat) := [(0,1),(0,2),(1,3),(1,4),(3,5),(5,6),(2,6),(4,7),(6,7),(0,8),(3,8),(7,8),(4,9),(8,9),(2,10),(8,10),(7,11),(9,11),(10,12),(5,12),(11,13),(12,13),(6,13),(10,14),(13,14),(14,15),(8,15),(6,15),(14,16),(12,16),(11,17),(15,17),(15,18),(9,18),(18,19),(13,19),(19,20),(16,20)]
def sessions : List (Nat × Nat) := [(0,17),(0,20),(0,13),(1,15),(6,20),(3,17),(2,19),(5,18),(4,16)]
def heights : List Nat := [0,1,1,2,2,3,4,5,6,7,7,8,8,9,10,11,11,12,12,13,14]
def height (v : Nat) := heights[v]?.getD 0
def key (w : Nat × Nat) : Nat × Nat := (min w.1 w.2, max w.1 w.2)

def physical : List (Nat × Nat) := wires.map key

theorem edge_inventory :
  vertices.length = 21 ∧ physical.length = 38 ∧ sessions.length = 9 ∧
  vertices.Nodup ∧ physical.Nodup ∧ sessions.Nodup ∧
  physical.all (fun w => vertices.contains w.1 && vertices.contains w.2 && (w.1 < w.2)) = true ∧
  sessions.all (fun w => vertices.contains w.1 && vertices.contains w.2 && (w.1 != w.2)) = true ∧
  (wires.map key).Nodup ∧
  (wires.map key).all physical.contains = true ∧
  physical.all (wires.map key).contains = true := by decide

theorem height_inventory :
  wires.all (fun w => height w.1 < height w.2) = true ∧
  vertices.all (fun v => height v ≤ 14) = true := by decide

theorem demand_timing :
  sessions.all (fun w => height w.1 < height w.2 ∧ height w.2 ≤ 14) = true := by decide

def batches : Nat := 414
def lastHeight : Nat := 14
def nRounds : Nat := 2 * (batches + lastHeight)
def nBits : Nat := 2 * batches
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

theorem finite_strict_arithmetic : nBits = 828 ∧ nRounds = 856 ∧
    59 * nRounds < 61 * nBits ∧ 61 * nBits - 59 * nRounds = 4 := by decide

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

#print axioms key_inj_of_wire
#print axioms shared_edge_capacity
#print axioms all_wire_receipts_are_causal

#print axioms edge_inventory
#print axioms height_inventory
#print axioms demand_timing
#print axioms round_in_range
#print axioms receipts_before_outgoing
#print axioms capacity_per_oriented_wire
#print axioms finite_strict_arithmetic
end TwentyOneSchedule
