import Generalizations.BGS.PolynomialLogTransfer
import Generalizations.Code.IntegralBlockProtocol

/-!
# Main proved amplification reduction

The input is an actual scalar seed, not a numerical proxy. The conclusion
constructs the same family of graphs, universal integer protocols and
ordinary shared-edge routing bounds. Concrete seed construction and the
final subdivision are separate integration steps.
-/

namespace LiLi.Generalizations.BGS

open LiLi.Generalizations.Code

namespace ScalarInstance

/-- The original fractional-flow predicate, with its decidable indexing
instances supplied classically rather than exposed as mathematical assumptions. -/
def RoutingFeasible (S : ScalarInstance) (r : ℝ) : Prop := by
  classical
  exact LiLi.PathCompleteness.FractionalFeasible
    (tail := fun e => S.graph.endpoint e false) (head := fun e => S.graph.endpoint e true)
    (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (fun _ => 1) r

theorem routingFeasible_ceiling (S : ScalarInstance) (r : ℝ) (h : S.RoutingFeasible r) :
    r ≤ S.ceiling := by
  classical
  exact S.routing_rate_le r h

theorem routingFeasible_polylog (S : ScalarInstance) (hgap : S.ceiling < 1)
    (n : ℕ) (r : ℝ) (h : (S.iterate n).RoutingFeasible r) :
    r * (Real.log (S.iterate n).vertexCount)^S.gapExponent ≤ 1 := by
  classical
  exact S.polylog_routing_bound hgap n r h

end ScalarInstance

/-- Full specialized BGS reduction, conditional only on the actual strict-gap
seed. The graph structure, capacities, codes and distance certificates are
constructed by `ScalarInstance.iterate`, not postulated by this theorem. -/
theorem conditional_amplification (S : ScalarInstance) (hgap : S.ceiling < 1) :
    ∃ (family : ℕ → ScalarInstance) (c : ℝ), 0 < c ∧
      (∀ N, N < (family N).vertexCount) ∧
      (∀ n (r : ℝ), 0 ≤ r → r < 1 →
        ∃ B : ℕ, 0 < B ∧
          Nonempty (IntegralBlockProtocol (family n).graph (family n).k B (B+(family n).T)) ∧
          r < (B:ℝ)/(B+(family n).T)) ∧
      (∀ n (r : ℝ), (family n).RoutingFeasible r →
        r * (Real.log (family n).vertexCount)^c ≤ 1) := by
  refine ⟨S.iterate,S.gapExponent,S.gapExponent_pos hgap,?_,?_,?_⟩
  · exact S.iterate_vertexCount_unbounded hgap
  · intro n r hr0 hr1
    exact (S.iterate n).finite_rates_approach_one r hr0 hr1
  · exact S.routingFeasible_polylog hgap

#print axioms conditional_amplification

end LiLi.Generalizations.BGS
