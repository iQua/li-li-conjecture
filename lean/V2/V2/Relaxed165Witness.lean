import V2.StridedFrames
import V2.Relaxed165Scalar
import V2.Relaxed165MetricFixed

namespace V2.Relaxed165
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 40000

noncomputable def finiteCode : CausalBinaryCode physicalGraph
    (fun i : Fin 100000 × Name => sourceSite i.2)
    (fun i : Fin 100000 × Name => sinkSite i.2) 700147 :=
  V2.StridedFrames.shiftedCode scalarCode 100000 7 (by decide) scalarEdgeResidueInjective

theorem finiteCodeShared : finiteCode.SharedCapacity :=
  V2.StridedFrames.shifted_shared scalarCode 100000 7 (by decide) scalarEdgeResidueInjective

theorem metricEdgesMatch : ∀ e : Cable,
    (physicalGraph.endpoint e false).val = Relaxed165Metric.cables[e.val]!.u ∧
    (physicalGraph.endpoint e true).val = Relaxed165Metric.cables[e.val]!.v := by native_decide

theorem metricNamesMatch : ∀ i : Name,
    (sourceSite i).val = Relaxed165Metric.names[i.val]!.src ∧
    (sinkSite i).val = Relaxed165Metric.names[i.val]!.dst := by native_decide

theorem sameGraphRoutingBound (P : Name → Type) [fP : ∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (fun e => physicalGraph.endpoint e false)
      (fun e => physicalGraph.endpoint e true) (sourceSite i) (sinkSite i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hf : ∀ i p, 0 ≤ flow i p)
    (hd : ∀ i, r ≤ ∑ p, flow i p)
    (hc : ∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r ≤ (563 : ℝ) / 3942 :=
  @Relaxed165Metric.allRoutingBoundFixed physicalGraph sourceSite sinkSite
    metricEdgesMatch metricNamesMatch P fP route flow r hf hd hc

theorem codingBeatsAllFractionalRouting :
    ∃ C : CausalBinaryCode physicalGraph
      (fun i : Fin 100000 × Name => sourceSite i.2)
      (fun i : Fin 100000 × Name => sinkSite i.2) 700147,
      C.SharedCapacity ∧
      ∀ (P : Name → Type) [∀ i, Fintype (P i)]
        (route : ∀ i, P i → UWalk (fun e => physicalGraph.endpoint e false)
          (fun e => physicalGraph.endpoint e true) (sourceSite i) (sinkSite i))
        (flow : ∀ i, P i → ℝ) (r : ℝ),
        (∀ i p, 0 ≤ flow i p) →
        (∀ i, r ≤ ∑ p, flow i p) →
        (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) →
        r < (100000 : ℝ) / 700147 := by
  refine ⟨finiteCode, finiteCodeShared, ?_⟩
  intro P _ route flow r hf hd hc
  exact (sameGraphRoutingBound P route flow r hf hd hc).trans_lt Relaxed165Metric.strict_rate_comparison

#print axioms codingBeatsAllFractionalRouting
end V2.Relaxed165
