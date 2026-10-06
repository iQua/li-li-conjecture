import FullStatement

/-!
# Regression checks against the existing operational model

These theorems inspect the actual finite graph, block-code, and real fractional
routing interfaces. They do not implement any of the new transformations.
-/

namespace LiLi.Generalizations.Audit

attribute [local instance] Classical.propDecidable

open LiLi.InputFamily LiLi.ConnectedWitness LiLi.ThroughputOne
open LiLi.PathCompleteness LiLi.FinalTheorem LiLi.FullStatement

/-- A routing ceiling cannot be negative: route zero flow on empty path families.
This check does not assume that an unspecified routing family is nonempty. -/
theorem routingBound_nonnegative (W : FiniteSeparation) : 0 ≤ W.routingBound := by
  classical
  apply W.routing_rate_le (fun _ => Fin 0)
    (fun _ p => Fin.elim0 p) (fun _ _ => 0) 0
  · intro _ p
    exact Fin.elim0 p
  · intro _
    simp
  · intro _
    simp

/-- The particular separating protocol has a strictly positive actual rate. -/
theorem separating_protocol_rate_positive (W : FiniteSeparation) :
    0 < (W.protocol.rate : ℝ) :=
  lt_of_le_of_lt (routingBound_nonnegative W) W.routingBound_lt

/-- Throughput one does not assert finite attainment; every code is merely at
most one, and its real finite-code rate remains an element of the rate set. -/
theorem separating_protocol_rate_le_one (W : FiniteSeparation)
    (h : IsLUB (achievableRates W.graph
      W.protocol.sessionSource W.protocol.sessionSink) 1) :
    (W.protocol.rate : ℝ) ≤ 1 :=
  h.1 (protocol_rate_achievable W)

/-- The actual all-simple-path routing predicate excludes rate one. -/
theorem no_fractional_unit_rate (W : FiniteSeparation)
    (h : IsLUB (achievableRates W.graph
      W.protocol.sessionSource W.protocol.sessionSink) 1) :
    ¬ FractionalFeasible
      (tail := fun e => W.graph.endpoint e false)
      (head := fun e => W.graph.endpoint e true)
      W.protocol.sessionSource W.protocol.sessionSink (fun _ => 1) 1 := by
  intro hroute
  exact (not_le_of_gt (routingBound_lt_one W h))
    (routing_feasible_rate_le W 1 hroute)

/-- A fully instantiated nonvacuous base witness, including a positive finite
code rate and exclusion of that very rate by the actual routing predicate. -/
theorem exists_nonvacuous_base_witness :
    ∃ W : FiniteSeparation,
      0 < W.sessions ∧ 0 < W.bits ∧ 0 < W.duration ∧
      0 ≤ W.routingBound ∧
      W.routingBound < (W.protocol.rate : ℝ) ∧
      0 < (W.protocol.rate : ℝ) ∧
      (W.protocol.rate : ℝ) ≤ 1 ∧
      IsLUB (achievableRates W.graph
        W.protocol.sessionSource W.protocol.sessionSink) 1 ∧
      ¬ FractionalFeasible
        (tail := fun e => W.graph.endpoint e false)
        (head := fun e => W.graph.endpoint e true)
        W.protocol.sessionSource W.protocol.sessionSink (fun _ => 1)
        (W.protocol.rate : ℝ) := by
  obtain ⟨W, hsup, _, hinfeasible⟩ :=
    exists_connected_simple_throughput_separation
  exact ⟨W, W.sessions_pos, W.bits_pos, W.duration_pos,
    routingBound_nonnegative W, W.routingBound_lt,
    separating_protocol_rate_positive W,
    separating_protocol_rate_le_one W hsup, hsup, hinfeasible⟩

end LiLi.Generalizations.Audit
