import TwentyOneSchedule
import Recut21Routing
import Code21Kernel

namespace TwentyOneBridge

open TwentyOneSchedule

def toNatPair (p : Fin 21 × Fin 21) : Nat × Nat := (p.1.val, p.2.val)

theorem routing_uses_same_graph :
    (List.finRange 38).map (fun i => toNatPair (Recut21Routing.edge i)) = wires ∧
    (List.finRange 9).map (fun i => toNatPair (Recut21Routing.dem i)) = sessions := by
  decide

theorem routing_never_matches_code
    (ps : List Recut21Routing.Packet) (bits rounds : Nat) (hr : 0 < rounds)
    (common : ∀ k, bits ≤ Recut21Routing.delivered ps k)
    (caps : ∀ e, Recut21Routing.edgeUse ps e ≤ rounds) :
    bits * nRounds < nBits * rounds := by
  have h := Recut21Routing.routing_upper ps bits rounds common caps
  change bits * 856 < 828 * rounds
  omega

def batchEnv (message : Fin 18 → Bool) : Nat → Bool :=
  Code21Kernel.env18
  (message 0) (message 1) (message 2) (message 3) (message 4) (message 5)
  (message 6) (message 7) (message 8) (message 9) (message 10) (message 11)
  (message 12) (message 13) (message 14) (message 15) (message 16) (message 17)

def batchExpected (message : Fin 18 → Bool) : List (Bool × Bool) :=
  [(message 0,message 1),(message 2,message 3),(message 4,message 5),
   (message 6,message 7),(message 8,message 9),(message 10,message 11),
   (message 12,message 13),(message 14,message 15),(message 16,message 17)]

theorem parallel_decode (stream : Fin batches → Fin 18 → Bool) (b : Fin batches) :
    Code21Kernel.deliver (batchEnv (stream b)) = batchExpected (stream b) := by
  unfold batchEnv batchExpected
  exact Code21Kernel.exactDecode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms routing_uses_same_graph
#print axioms routing_never_matches_code
#print axioms parallel_decode
end TwentyOneBridge
