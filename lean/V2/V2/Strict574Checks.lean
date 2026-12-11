import V2.Strict574

/-! Executable certificate reflection. The three large boolean checks here use
Lean's native evaluator; their exact trusted axioms are printed below. This
module is a finite certificate check, not by itself a semantic routing or
network-coding theorem. -/

namespace V2.Strict574

set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem dimensions :
    witness.n = 574 ∧ witness.edges.size = 777 ∧ witness.demands.size = 42 ∧
      witness.rounds = 36 ∧ bits = 219352 ∧ duration = bits + witness.rounds := by decide

theorem graph_checked : V2.graphOK witness = true := by native_decide
theorem terminal_degree_checked : V2.subcubicLeavesOK witness = true := by native_decide
theorem tape_checked : V2.replayOK witness = true := by native_decide
theorem metric_checked : V2.metricOK witness Q H = true := by native_decide

theorem rates_cross_multiply : Q * duration < H * bits := by decide

#eval (witness.n, witness.edges.size, witness.demands.size, witness.rounds, Q, H, bits, duration)
#print axioms dimensions
#print axioms graph_checked
#print axioms terminal_degree_checked
#print axioms tape_checked
#print axioms metric_checked
#print axioms rates_cross_multiply

end V2.Strict574
