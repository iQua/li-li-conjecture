import FifteenSchedule
import Routing15
import Code15Kernel

namespace FifteenBridge

open FifteenSchedule

def toNatPair (p : Fin 15 × Fin 15) : Nat × Nat := (p.1.val, p.2.val)

theorem routing_uses_same_graph :
    (List.finRange 34).map (fun i => toNatPair (Routing15.edge i)) = wires ∧
    (List.finRange 11).map (fun i => toNatPair (Routing15.dem i)) = sessions := by
  decide

theorem routing_never_matches_code
    (ps : List Routing15.Packet) (bits rounds : Nat) (hr : 0 < rounds)
    (common : ∀ k, bits ≤ Routing15.delivered ps k)
    (caps : ∀ e, Routing15.edgeUse ps e ≤ rounds) :
    bits * nRounds < nBits * rounds := by
  have h := Routing15.routing_upper ps bits rounds common caps
  change bits * 786 < 758 * rounds
  omega

def batchEnv (message : Fin 22 → Bool) : Nat → Bool :=
  Code15Kernel.env22 (message 0) (message 1) (message 2) (message 3) (message 4) (message 5) (message 6) (message 7) (message 8) (message 9) (message 10) (message 11) (message 12) (message 13) (message 14) (message 15) (message 16) (message 17) (message 18) (message 19) (message 20) (message 21)

def batchExpected (message : Fin 22 → Bool) : List (Bool × Bool) :=
  [(message 0,message 1),(message 2,message 3),(message 4,message 5),(message 6,message 7),(message 8,message 9),(message 10,message 11),(message 12,message 13),(message 14,message 15),(message 16,message 17),(message 18,message 19),(message 20,message 21)]

#print axioms routing_uses_same_graph
#print axioms routing_never_matches_code
end FifteenBridge
