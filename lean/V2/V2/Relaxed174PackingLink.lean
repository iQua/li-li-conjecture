import V2.Relaxed174Primal
import V2.Relaxed174Witness

/-! Transport the verified 366-path Nat-numbered routing packing to the
Fin 174 graph of the binary code, preserving every physical cable use. -/
namespace V2.Relaxed174
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def castWalk {V E : Type*} {t h : E → V} {u v a b : V}
    (p : UWalk t h u v) (hu : u = a) (hv : v = b) : UWalk t h a b :=
  hu ▸ hv ▸ p

private theorem castWalk_marks {V E : Type*} {t h : E → V} {u v a b : V}
    (p : UWalk t h u v) (hu : u = a) (hv : v = b) (q : E → Nat) :
    (castWalk p hu hv).marks q = p.marks q := by
  cases hu
  cases hv
  rfl

private def site (u : Nat) : Vertex := Fin.ofNat 174 u

private theorem siteEdges : ∀ e : Cable,
    physicalGraph.endpoint e false = site (V2.tail witness e) ∧
    physicalGraph.endpoint e true = site (V2.head witness e) := by
  native_decide

private theorem siteNames : ∀ i : Name,
    site witness.demands[i.val]!.src = sourceSite i ∧
    site witness.demands[i.val]!.dst = sinkSite i := by
  native_decide

abbrev PhysicalWalk (u v : Vertex) :=
  UWalk (fun e : Cable => physicalGraph.endpoint e false)
    (fun e : Cable => physicalGraph.endpoint e true) u v

private def edgeMap (e : Cable) :
    PhysicalWalk (site (V2.tail witness e)) (site (V2.head witness e)) :=
  castWalk (t := fun e : Cable => physicalGraph.endpoint e false)
    (h := fun e : Cable => physicalGraph.endpoint e true)
    (.forward e (.nil _)) (siteEdges e).1 (siteEdges e).2

private theorem edgeMap_marks (q : Cable → Nat) (e : Cable) :
    (edgeMap e).marks q = q e := by
  unfold edgeMap
  rw [castWalk_marks]
  simp [UWalk.marks]

def routeOnPhysical {r : ℝ} (f : V2.RoutingFeasible witness r)
    (i : Name) (p : f.P i) : PhysicalWalk (sourceSite i) (sinkSite i) :=
  castWalk ((f.route i p).mapWalk site edgeMap) (siteNames i).1 (siteNames i).2

theorem routeOnPhysical_usage {r : ℝ} (f : V2.RoutingFeasible witness r)
    (i : Name) (p : f.P i) (e : Cable) :
    (routeOnPhysical f i p).edgeUsage e = (f.route i p).edgeUsage e := by
  unfold routeOnPhysical UWalk.edgeUsage
  rw [castWalk_marks]
  simpa only [edgeMap_marks] using!
    UWalk.mapWalk_marks site edgeMap (fun k => if k = e then 1 else 0) (f.route i p)

structure PhysicalRoutingFeasible (r : ℝ) where
  P : Name → Type
  finite : ∀ i, Fintype (P i)
  route : ∀ i, P i → PhysicalWalk (sourceSite i) (sinkSite i)
  flow : ∀ i, P i → ℝ
  positive : ∀ i p, 0 ≤ flow i p
  each : ∀ i, letI := finite i; r ≤ ∑ p, flow i p
  shared : ∀ e : Cable, letI := finite;
    (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1

noncomputable def physicalPacking {r : ℝ} (f : V2.RoutingFeasible witness r) :
    PhysicalRoutingFeasible r where
  P := f.P
  finite := f.finite
  route := routeOnPhysical f
  flow := f.flow
  positive := f.positive
  each := f.each
  shared := by
    intro e
    simp_rw [routeOnPhysical_usage]
    exact f.shared e

noncomputable def physicalLower : PhysicalRoutingFeasible ((603 : ℝ) / 604) :=
  physicalPacking realLower

theorem exactPhysicalFractionalOptimum :
    IsGreatest {r : ℝ | Nonempty (PhysicalRoutingFeasible r)} ((603 : ℝ) / 604) := by
  refine ⟨⟨physicalLower⟩, ?_⟩
  intro r hr
  obtain ⟨f⟩ := hr
  letI := f.finite
  exact sameGraphRoutingBound f.P f.route f.flow r f.positive f.each f.shared

#print axioms routeOnPhysical_usage
#print axioms exactPhysicalFractionalOptimum
end V2.Relaxed174
