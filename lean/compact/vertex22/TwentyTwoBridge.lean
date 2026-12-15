import TwentyTwoSchedule
import Recut22Routing

namespace TwentyTwoBridge

open TwentyTwoSchedule

/-- Maps the consecutive routing-table numbering to the public circuit numbering. -/
def site (v : Fin 22) : Nat := vertices[v.val]?.getD 0

def routingWires : List (Nat × Nat) :=
  (List.finRange 39).map (fun e =>
    let p := Recut22Routing.edge e
    key (site p.1, site p.2))

def routingSessions : List (Nat × Nat) :=
  (List.finRange 9).map (fun k =>
    let p := Recut22Routing.dem k
    (site p.1, site p.2))

theorem routing_uses_same_graph :
    routingWires.Nodup ∧
    routingWires.all physical.contains = true ∧
    physical.all routingWires.contains = true ∧
    routingSessions = sessions.take 7 ++ (sessions.drop 7).reverse := by
  decide

theorem routing_never_matches_code
    (ps : List Recut22Routing.Packet) (bits rounds : Nat) (hr : 0 < rounds)
    (common : ∀ k, bits ≤ Recut22Routing.delivered ps k)
    (caps : ∀ e, Recut22Routing.edgeUse ps e ≤ rounds) :
    bits * nRounds < nBits * rounds := by
  have h := Recut22Routing.routing_upper ps bits rounds common caps
  change bits * 800 < 766 * rounds
  omega

#print axioms routing_uses_same_graph
#print axioms routing_never_matches_code
end TwentyTwoBridge
