import CountSound
import CountCover
import ProofOrdinary
import ProofQuick
import ProofHeavy
import Proof189
import Proof226
import ProofRemove
import ProofBind
import ProofCount

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

/-! # The numbers of orbits, vertices and extreme rays -/

namespace NineSites.Replay.Count
open Topo

theorem checked : Census actualCount := sound acceptCount

theorem covered : RayCover actualCount := by
  exact cover (d := actualCount) (t := tracesText) (first acceptBind)
    acceptOrdinary acceptQuick acceptHeavy accept189 accept226 acceptRemove checked

theorem list_nine :
    actualCount.size = 1056368 ∧
    (∀ i < actualCount.size, vertexOf (actualCount.getD i #[]) ∈
      (metricPolytope 9).extremePoints ℝ) ∧
    ∀ d ∈ (metricPolytope 9).extremePoints ℝ,
      ∃! i, i < actualCount.size ∧ ∃ σ π, d = move σ π (vertexOf (actualCount.getD i #[])) :=
  Topo.list_nine covered checked

theorem orbits_nine :
    {O | ∃ d ∈ (metricPolytope 9).extremePoints ℝ, O = {e | ∃ σ π, e = move σ π d}}.ncard =
      1056368 :=
  Topo.orbits_nine covered checked

theorem vertices_nine :
    ((metricPolytope 9).extremePoints ℝ).ncard = 91726276684800 :=
  Topo.vertices_nine covered checked

theorem extreme_rays_nine :
    (extremeRays (metricCone 9)).ncard = 2550642533560 :=
  Topo.extreme_rays_nine covered checked

#print axioms checked
#print axioms covered
#print axioms list_nine
#print axioms orbits_nine
#print axioms vertices_nine
#print axioms extreme_rays_nine
end NineSites.Replay.Count
