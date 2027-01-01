import SupplementPoint
import NineSites.StepTheorem

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace NineSites.Supplement
open NineSites.Topo NineSites.Cone NineSites.Met NineSites.Mom

theorem feasible : isPoint point = true := by decide +kernel

theorem fullRank :
    highRank (rowVecs (tightRows point)) (firstMask (tightRows point).length) 36 = true := by
  decide +kernel

/-- The supplementary point spans an extreme ray of the homogenized metric polytope. -/
theorem extreme : Cone.Ray (En 9) Finset.univ (vecOf 9 point) := by
  obtain ⟨_, _, _, h⟩ := ray_of_rank feasible (by rw [active]; decide) fullRank
  exact h

#print axioms extreme
end NineSites.Supplement
