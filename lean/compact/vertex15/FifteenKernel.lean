import Code15Locality
import FifteenBridge
import Routing15Primal

namespace FifteenKernel

open FifteenSchedule
open FifteenBridge

theorem code_uses_same_graph :
    Code15Locality.hs = heights ∧
    Code15Locality.demands = sessions ∧
    Code15Locality.edges.all wires.contains = true ∧
    wires.all Code15Locality.edges.contains = true := by
  decide

def runOneBatch (m : Fin 22 → Bool) : List (Bool × Bool) :=
  Code15Locality.deliver (batchEnv m)

theorem wired_batch_decode (stream : Fin batches → Fin 22 → Bool) (b : Fin batches) :
    runOneBatch (stream b) = batchExpected (stream b) := by
  unfold runOneBatch batchEnv batchExpected
  exact Code15Locality.exactDecode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- On the 15-site instance defined by the step rule, the checked local program
decodes eleven arbitrary 2-bit streams, its bit calendar uses at most one
transmission per physical edge in every round, and no routing reaches its rate
758/786 under the shared edge bounds; a routing of rate 54/56 = 27/28 exists.
Integer masses permit common-denominator scaling of any rational routing. -/
theorem strict_binary_coding_over_routing :
    (wires = ruleEdges ∧ sessions = ruleDemands) ∧
    ((List.finRange 34).map (fun i => toNatPair (Routing15.edge i)) = wires ∧
     (List.finRange 11).map (fun i => toNatPair (Routing15.dem i)) = sessions) ∧
    (Code15Locality.hs = heights ∧ Code15Locality.demands = sessions ∧
     Code15Locality.edges.all wires.contains = true ∧
     wires.all Code15Locality.edges.contains = true) ∧
    (vertices.length = 15 ∧ physical.length = 34 ∧ sessions.length = 11) ∧
    Code15Locality.valid = true ∧
    (∀ (stream : Fin batches → Fin 22 → Bool) (b : Fin batches),
        runOneBatch (stream b) = batchExpected (stream b)) ∧
    (∀ (b : Fin batches) (w : Nat × Nat), w ∈ wires → ∀ i : Fin 2,
        bitRound b w.1 i < nRounds) ∧
    (∀ (b : Fin batches) (d : Nat × Nat), d ∈ sessions → ∀ i : Fin 2,
        bitRound b d.2 i < nRounds) ∧
    (∀ (b : Nat) (w z : Nat × Nat), w ∈ wires → w.2 = z.1 → ∀ i j : Fin 2,
        bitRound b w.1 i < bitRound b z.1 j) ∧
    (∀ (a b : Nat × Nat) (x y i j : Nat),
      a ∈ wires → b ∈ wires → i < 2 → j < 2 → key a = key b →
      bitRound x a.1 i = bitRound y b.1 j → a = b ∧ x = y ∧ i = j) ∧
    (nBits = 758 ∧ nRounds = 786 ∧ 27 * nRounds < 28 * nBits) ∧
    (∀ (ps : List Routing15.Packet) (bits rounds : Nat), 0 < rounds →
      (∀ k, bits ≤ Routing15.delivered ps k) →
      (∀ e, Routing15.edgeUse ps e ≤ rounds) →
      bits * nRounds < nBits * rounds) ∧
    (∃ ps, (∀ k, Routing15.delivered ps k = 54) ∧
      (∀ e, Routing15.edgeUse ps e = 56)) := by
  exact ⟨instance_from_rule, routing_uses_same_graph, code_uses_same_graph,
    ⟨rfl, rfl, rfl⟩, Code15Locality.locality, wired_batch_decode, every_send_in_range,
    every_delivery_in_range, all_wire_receipts_are_causal, shared_edge_capacity,
    ⟨finite_strict_arithmetic.1, finite_strict_arithmetic.2.1, finite_strict_arithmetic.2.2.1⟩,
    routing_never_matches_code, Routing15.scaled_routing_witness⟩

#print axioms code_uses_same_graph
#print axioms wired_batch_decode
#print axioms strict_binary_coding_over_routing
#print axioms FifteenSchedule.k33_subdivision
end FifteenKernel
