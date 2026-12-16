import UnitWidthEdgesAll
import UnitWidthSlotsAll
import UnitWidthLiftMinor
import UnitWidthLiftBase
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem width_le_three : WidthLE supply 3 := by
  refine attach_width (k := 347) baseDecomposition 3 liftedneighbors liftedanchors
    (fun i hi => baseWidthProof ⟨i,hi⟩) (by decide) ?_ ?_ ?_ supplyOnlyAttaches
  · intro j hj
    exact (allSlotsFit j hj).1
  · intro j hj v hv
    exact of_decide_eq_true (List.all_eq_true.mp (allSlotsFit j hj).2.2.1 v hv)
  · intro j hj
    have hh : (liftedneighbors j).length = (if j < 227 then 2 else 1) := (allSlotsFit j hj).2.1
    by_cases h : j < 227
    · rw [ite_eq_left h] at hh
      exact Nat.le_of_eq hh
    · rw [ite_eq_right h] at hh
      rw [hh]
      exact Nat.le_succ _

theorem width_exactly_three : WidthExactlyThree supply :=
  ⟨width_le_three, k4_not_width_two minor⟩

theorem actualLinks_width_exactly_three :
    WidthExactlyThree (graphOf 374 (links.map fun e => (e.u,e.v))) := width_exactly_three

#print axioms actualLinks_width_exactly_three

end ThreeFansUnit.Bipartite374

