import Code21Locality
import TwentyOneBridge
import Recut21Primal

namespace TwentyOneKernel

open TwentyOneSchedule
open TwentyOneBridge

theorem code_uses_same_graph :
    Code21Locality.hs = heights ∧
    Code21Locality.demands = sessions ∧
    Code21Locality.edges.all wires.contains = true ∧
    wires.all Code21Locality.edges.contains = true := by
  decide

def runOneBatch (m : Fin 18 → Bool) : List (Bool × Bool) :=
  Code21Locality.replayDeliveries.map (Code21Kernel.ePair (batchEnv m))

theorem wired_batch_decode (stream : Fin batches → Fin 18 → Bool) (b : Fin batches) :
    runOneBatch (stream b) = batchExpected (stream b) := by
  unfold runOneBatch
  rw [Code21Locality.replayIsExact]
  exact parallel_decode stream b

/-- On one common 21-site undirected physical instance, the checked local
program decodes nine arbitrary streams, its bit calendar uses at most one
transmission per physical edge in every round, and no routing at that rate
can satisfy the shared edge bounds. Integer masses permit common-denominator
scaling of any rational routing allocation. -/
theorem strict_binary_coding_over_routing :
    ((List.finRange 38).map (fun i => toNatPair (Recut21Routing.edge i)) = wires ∧
     (List.finRange 9).map (fun i => toNatPair (Recut21Routing.dem i)) = sessions) ∧
    (Code21Locality.hs = heights ∧ Code21Locality.demands = sessions ∧
     Code21Locality.edges.all wires.contains = true ∧
     wires.all Code21Locality.edges.contains = true) ∧
    (vertices.length = 21 ∧ physical.length = 38 ∧ sessions.length = 9) ∧
    Code21Locality.valid = true ∧
    (∀ (stream : Fin batches → Fin 18 → Bool) (b : Fin batches),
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
    (nBits = 828 ∧ nRounds = 856 ∧ 59 * nRounds < 61 * nBits) ∧
    (∀ (ps : List Recut21Routing.Packet) (bits rounds : Nat), 0 < rounds →
      (∀ k, bits ≤ Recut21Routing.delivered ps k) →
      (∀ e, Recut21Routing.edgeUse ps e ≤ rounds) →
      bits * nRounds < nBits * rounds) ∧
    (∃ ps, (∀ k, Recut21Routing.delivered ps k = 59) ∧
      (∀ e, Recut21Routing.edgeUse ps e = 61)) := by
  exact ⟨routing_uses_same_graph, code_uses_same_graph, ⟨rfl, rfl, rfl⟩,
    Code21Locality.locality, wired_batch_decode, every_send_in_range,
    every_delivery_in_range, all_wire_receipts_are_causal, shared_edge_capacity,
    ⟨finite_strict_arithmetic.1, finite_strict_arithmetic.2.1, finite_strict_arithmetic.2.2.1⟩,
    routing_never_matches_code, Recut21Routing.scaled_routing_witness⟩

#print axioms code_uses_same_graph
#print axioms wired_batch_decode
#print axioms strict_binary_coding_over_routing
end TwentyOneKernel
