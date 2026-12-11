import V2.Metric
import V2.Relaxed174
import V2.Strict574Checks

namespace V2
open LiLi.RoutingMetric
open scoped BigOperators

/-- Every finite support of real nonnegative flows on genuine undirected walks,
with one capacity budget per physical edge, obeys the stated common-rate bound. -/
def RoutingBound (c : Case) (upper : ℝ) : Prop :=
  ∀ (P : Fin c.demands.size → Type) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (tail c) (head c) c.demands[i.val]!.src c.demands[i.val]!.dst)
    (flow : ∀ i, P i → ℝ) (r : ℝ),
    (∀ i p, 0 ≤ flow i p) →
    (∀ i, r ≤ ∑ p, flow i p) →
    (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) →
    r ≤ upper

theorem routingBoundBy (c : Case) (q h : Nat) (hpos : 0 < h)
    (hcert : metricOK c q h = true)
    (hQ : (∑ e : Fin c.edges.size, w c e) = q)
    (hH : (∑ i : Fin c.demands.size, c.demands[i.val]!.lower) = h) :
    RoutingBound c ((q : ℝ) / (h : ℝ)) := by
  intro P _ route flow r hf hd hc
  exact (le_div_iff₀ (by exact_mod_cast hpos)).mpr (allRouter c q h hcert hQ hH P route flow r hf hd hc)

theorem relaxed174_routing_upper :
    RoutingBound Relaxed174.witness ((603 : ℝ) / 604) := by
  refine routingBoundBy _ 603 604 (by decide) Relaxed174.routing_dual_certificate ?_ ?_
  · native_decide
  · native_decide

theorem strict574_routing_upper :
    RoutingBound Strict574.witness ((537 : ℝ) / 538) := by
  refine routingBoundBy _ 537 538 (by decide) Strict574.metric_checked ?_ ?_
  · native_decide
  · native_decide

#print axioms routingBoundBy
#print axioms relaxed174_routing_upper
#print axioms strict574_routing_upper
end V2
