import V2.TypedRouting
import V2.Strict574Checks
import V2.Strict574Scalar
import V2.Frames

namespace V2.Strict574
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sourceSite (i : Name) : Vertex := Fin.ofNat 574 witness.demands[i.val]!.src
def sinkSite (i : Name) : Vertex := Fin.ofNat 574 witness.demands[i.val]!.dst

theorem edgeEndpointsMatch : ∀ e : Cable,
    (physicalGraph.endpoint e false).val = witness.edges[e.val]!.u ∧
    (physicalGraph.endpoint e true).val = witness.edges[e.val]!.v := by native_decide

noncomputable def finiteCode : CausalBinaryCode physicalGraph
    (fun i : Fin 219352 × Name => sourceSite i.2)
    (fun i : Fin 219352 × Name => sinkSite i.2) 219388 :=
  V2.Frames.shiftedCode scalarCode 219352 scalar_edge_injective

theorem finiteCodeShared : finiteCode.SharedCapacity :=
  V2.Frames.shifted_shared scalarCode 219352 scalar_edge_injective

theorem sameGraphRoutingBound (P : Name → Type) [fP : ∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (fun e => physicalGraph.endpoint e false)
      (fun e => physicalGraph.endpoint e true) (sourceSite i) (sinkSite i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hf : ∀ i p, 0 ≤ flow i p)
    (hd : ∀ i, r ≤ ∑ p, flow i p)
    (hc : ∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r ≤ (537 : ℝ) / 538 :=
  @V2.routingBoundOnGraph witness 574 physicalGraph sourceSite sinkSite
    edgeEndpointsMatch (fun i => ⟨(matchedTerminals i).1, (matchedTerminals i).2.1⟩)
    537 538 (by decide) metric_checked P fP route flow r hf hd hc

theorem codingBeatsAllFractionalRouting :
    ∃ C : CausalBinaryCode physicalGraph
      (fun i : Fin 219352 × Name => sourceSite i.2)
      (fun i : Fin 219352 × Name => sinkSite i.2) 219388,
      C.SharedCapacity ∧
      ∀ (P : Name → Type) [∀ i, Fintype (P i)]
        (route : ∀ i, P i → UWalk (fun e => physicalGraph.endpoint e false)
          (fun e => physicalGraph.endpoint e true) (sourceSite i) (sinkSite i))
        (flow : ∀ i, P i → ℝ) (r : ℝ),
        (∀ i p, 0 ≤ flow i p) →
        (∀ i, r ≤ ∑ p, flow i p) →
        (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) →
        r < (219352 : ℝ) / 219388 := by
  refine ⟨finiteCode, finiteCodeShared, ?_⟩
  intro P _ route flow r hf hd hc
  exact (sameGraphRoutingBound P route flow r hf hd hc).trans_lt (by norm_num)

#print axioms codingBeatsAllFractionalRouting
end V2.Strict574
