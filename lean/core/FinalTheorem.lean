import CompleteReduction
import InputFamilyRecursion
import PathCompleteness

/-!
# Instantiated finite connected simple separation

This theorem instantiates the proved input family and the complete reduction.
The code is exact binary-linear and finite; the routing comparator allows
arbitrary nonnegative real weights on all ordinary undirected simple paths.
It does not assert that the result has received external mathematical review.
-/
namespace LiLi.FinalTheorem

open LiLi.InputFamily LiLi.ConnectedWitness LiLi.CompleteReduction
open LiLi.PathCompleteness
attribute [local instance] Classical.propDecidable

/-- No input existence, code-compiler, projection, girth, distance or component
certificate remains as a hypothesis of this instantiated existence theorem. -/
theorem exists_finiteSeparation : Nonempty FiniteSeparation := by
  classical
  obtain ⟨D,C,hshared,hd,hcard⟩ := exists_h3_shared_input
  have hf : 0 < D.cut.card := Finset.card_pos.mpr D.cut_nonempty
  have hcut : 24*13122*D.cut.card < Fintype.card D.I := by nlinarith
  exact ⟨counterexampleOfInput C hshared D.cut 390625 hd (by norm_num) hcut⟩

theorem routing_feasible_rate_le (W : FiniteSeparation) (r : ℝ)
    (h : FractionalFeasible
      (tail := fun e => W.graph.endpoint e false) (head := fun e => W.graph.endpoint e true)
      W.protocol.sessionSource W.protocol.sessionSink (fun _ => 1) r) :
    r ≤ W.routingBound := by
  classical
  obtain ⟨flow,hflow,hdemand,hcapacity⟩ := h
  exact W.routing_rate_le
    (fun i => SimplePath (fun e => W.graph.endpoint e false) (fun e => W.graph.endpoint e true)
      (W.protocol.sessionSource i) (W.protocol.sessionSink i))
    (fun _ p => p.val) flow r hflow hdemand hcapacity

theorem no_fractional_routing_at_code_rate (W : FiniteSeparation) :
    ¬ FractionalFeasible
      (tail := fun e => W.graph.endpoint e false) (head := fun e => W.graph.endpoint e true)
      W.protocol.sessionSource W.protocol.sessionSink (fun _ => 1) (W.protocol.rate : ℝ) := by
  intro h
  exact (not_le_of_gt W.routingBound_lt) (routing_feasible_rate_le W _ h)

/-- The actual finite achievable code rate is infeasible for all fractional
routing, on a graph carrying the connected/simple/distinct-terminal proofs. -/
theorem exists_connected_simple_counterexample :
    ∃ W : FiniteSeparation,
      ¬ FractionalFeasible
        (tail := fun e => W.graph.endpoint e false) (head := fun e => W.graph.endpoint e true)
        W.protocol.sessionSource W.protocol.sessionSink (fun _ => 1) (W.protocol.rate : ℝ) := by
  obtain ⟨W⟩ := exists_finiteSeparation
  exact ⟨W,no_fractional_routing_at_code_rate W⟩

#print axioms exists_finiteSeparation
#print axioms routing_feasible_rate_le
#print axioms exists_connected_simple_counterexample

end LiLi.FinalTheorem
