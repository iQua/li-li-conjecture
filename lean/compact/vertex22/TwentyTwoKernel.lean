import TwentyTwoBridge
import Recut22Primal

namespace TwentyTwoKernel

open TwentyTwoSchedule TwentyTwoBridge

/-- The locality and schedule certificates use the register circuit's actual
paid wires. The routing bounds and witness apply on the same shared edges;
the routing table interchanges the last two entries of the demand list. -/
theorem strict_binary_coding_over_routing :
    (routingWires.Nodup ∧
     routingWires.all physical.contains = true ∧
     physical.all routingWires.contains = true ∧
     routingSessions = sessions.take 7 ++ (sessions.drop 7).reverse) ∧
    (vertices.length = 22 ∧ physical.length = 39 ∧ sessions.length = 9) ∧
    FivePortBinary.localityValid = true ∧
    (∀ (stream : Fin batches → FivePortBinary.Msg Bool) (b : Fin batches),
      (FivePortBinary.runPhysical (stream b)).1 = stream b ∧
      ((FivePortBinary.runPhysical (stream b)).2.map fun (s,t,_) => (s,t)) = wires) ∧
    (∀ (b : Fin batches) (w : Nat × Nat), w ∈ wires → ∀ i : Fin 2,
        bitRound b w.1 i < nRounds) ∧
    (∀ (b : Fin batches) (d : Nat × Nat), d ∈ sessions → ∀ i : Fin 2,
        bitRound b d.2 i < nRounds) ∧
    (∀ (b : Nat) (w z : Nat × Nat), w ∈ wires → w.2 = z.1 → ∀ i j : Fin 2,
        bitRound b w.1 i < bitRound b z.1 j) ∧
    (∀ (a b : Nat × Nat) (x y i j : Nat),
      a ∈ wires → b ∈ wires → i < 2 → j < 2 → key a = key b →
      bitRound x a.1 i = bitRound y b.1 j → a = b ∧ x = y ∧ i = j) ∧
    (nBits = 766 ∧ nRounds = 800 ∧ 45 * nRounds < 47 * nBits) ∧
    (∀ (ps : List Recut22Routing.Packet) (bits rounds : Nat),
      (∀ k, bits ≤ Recut22Routing.delivered ps k) →
      (∀ e, Recut22Routing.edgeUse ps e ≤ rounds) →
      47 * bits ≤ 45 * rounds) ∧
    (∀ (ps : List Recut22Routing.Packet) (bits rounds : Nat), 0 < rounds →
      (∀ k, bits ≤ Recut22Routing.delivered ps k) →
      (∀ e, Recut22Routing.edgeUse ps e ≤ rounds) →
      bits * nRounds < nBits * rounds) ∧
    (∃ ps, (∀ k, Recut22Routing.delivered ps k = 45) ∧
      (∀ e, Recut22Routing.edgeUse ps e = 47)) := by
  exact ⟨routing_uses_same_graph, ⟨rfl, rfl, rfl⟩, FivePortBinary.locality,
    (fun stream b => FivePortBinary.paidTraceDecodes (stream b)),
    every_send_in_range, every_delivery_in_range, all_wire_receipts_are_causal,
    shared_edge_capacity,
    ⟨finite_strict_arithmetic.1, finite_strict_arithmetic.2.1, finite_strict_arithmetic.2.2.1⟩,
    Recut22Routing.routing_upper, routing_never_matches_code,
    Recut22Routing.scaled_routing_witness⟩

#print axioms strict_binary_coding_over_routing
end TwentyTwoKernel
