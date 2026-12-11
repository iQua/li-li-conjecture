import V2.Relaxed165Metric

namespace V2.Relaxed165Metric
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators

theorem allRoutingBoundFixed
    (G : EdgeGraph (Fin 165) (Fin 349))
    (source sink : Fin 2108 → Fin 165)
    (me : ∀ e : Fin 349,
          (G.endpoint e false).val = metricCase.edges[e.val]!.u ∧
          (G.endpoint e true).val = metricCase.edges[e.val]!.v)
    (mt : ∀ i : Fin 2108,
          (source i).val = metricCase.demands[i.val]!.src ∧
          (sink i).val = metricCase.demands[i.val]!.dst)
    (P : Fin 2108 → Type) [fP : ∀ i, Fintype (P i)]
    (routes : ∀ i, P i → UWalk (fun e => G.endpoint e false)
                            (fun e => G.endpoint e true) (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hf : ∀ i p, 0 ≤ flow i p)
    (hd : ∀ i, r ≤ ∑ p, flow i p)
    (hc : ∀ e, (∑ i, ∑ p, flow i p * ((routes i p).edgeUsage e : ℝ)) ≤ 1) :
    r ≤ (563 : ℝ) / 3942 := by
  have hG := @allRoutingBoundOnSameGraph
  simp only [V2.tail, V2.head] at hG
  rw [dimensions.2.1, dimensions.2.2.1] at hG
  exact @hG G source sink me mt P fP routes flow r hf hd hc

#print axioms allRoutingBoundFixed
end V2.Relaxed165Metric
