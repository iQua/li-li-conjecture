import V2.TypedRouting
import V2.Relaxed174Scalar

namespace V2.Relaxed174
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem sameGraphRoutingBound (P : Name → Type) [fP : ∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (fun e => physicalGraph.endpoint e false)
      (fun e => physicalGraph.endpoint e true) (sourceSite i) (sinkSite i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hf : ∀ i p, 0 ≤ flow i p)
    (hd : ∀ i, r ≤ ∑ p, flow i p)
    (hc : ∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r ≤ (603 : ℝ) / 604 :=
  @V2.routingBoundOnGraph witness 174 physicalGraph sourceSite sinkSite
    edgeEndpointsMatch (fun i => ⟨(matchedTerminals i).1, (matchedTerminals i).2.1⟩)
    603 604 (by decide) routing_dual_certificate P fP route flow r hf hd hc

theorem codingBeatsAllFractionalRouting :
    ∃ C : CausalBinaryCode physicalGraph
      (fun i : Fin 219352 × Name => sourceSite i.2)
      (fun i : Fin 219352 × Name => sinkSite i.2) 219374,
      C.SharedCapacity ∧
      ∀ (P : Name → Type) [∀ i, Fintype (P i)]
        (route : ∀ i, P i → UWalk (fun e => physicalGraph.endpoint e false)
          (fun e => physicalGraph.endpoint e true) (sourceSite i) (sinkSite i))
        (flow : ∀ i, P i → ℝ) (r : ℝ),
        (∀ i p, 0 ≤ flow i p) →
        (∀ i, r ≤ ∑ p, flow i p) →
        (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) →
        r < (219352 : ℝ) / 219374 := by
  refine ⟨blockCode 219352, block_shared 219352, ?_⟩
  intro P _ route flow r hf hd hc
  exact (sameGraphRoutingBound P route flow r hf hd hc).trans_lt (by norm_num)

#print axioms codingBeatsAllFractionalRouting
end V2.Relaxed174
