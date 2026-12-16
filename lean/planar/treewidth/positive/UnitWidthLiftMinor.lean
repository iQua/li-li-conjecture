import UnitWidthLiftData

namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 10000
set_option maxHeartbeats 0
private def branches (i : Fin 4) : List (Fin 374) :=
  (#[[0,27,101,105],[1,75,9,70,8,81,79],[2,85,3,86],[4]] : Array (List (Fin 374)))[i.val]?.getD []
private def pairs (i j : Fin 4) : Fin 374 × Fin 374 :=
  (#[#[(0,0),(27,1),(101,2),(105,4)],#[(1,27),(0,0),(81,2),(79,4)],#[(2,101),(2,81),(0,0),(86,4)],#[(4,105),(4,79),(4,86),(0,0)]] : Array (Array (Fin 374 × Fin 374)))[i.val]?.getD #[] |>.getD j.val (0,0)
private theorem branch_connected : ∀ i : Fin 4, PlanarV2.ConnectedBranch supply (branches i) := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i
  rcases cases4 i with q | q | q | q <;> subst i
  · exact (.join (u := 0) (v := 105) (.join (u := 0) (v := 101) (.join (u := 0) (v := 27) (.single 0) (.single 27) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 101) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 105) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact (.join (u := 8) (v := 79) (.join (u := 9) (v := 81) (.join (u := 70) (v := 8) (.join (u := 1) (v := 70) (.join (u := 75) (v := 9) (.join (u := 1) (v := 75) (.single 1) (.single 75) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 70) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 81) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 79) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact (.join (u := 3) (v := 86) (.join (u := 85) (v := 3) (.join (u := 2) (v := 85) (.single 2) (.single 85) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.single 86) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact (.single 4)

private theorem disjoint_checked : ∀ i j : Fin 4, i ≠ j → ((branches i).all fun v => decide (v ∉ branches j)) = true := by
  decide +kernel

private theorem touching_checked : ∀ i j : Fin 4, i ≠ j →
    (pairs i j).1 ∈ branches i ∧ (pairs i j).2 ∈ branches j ∧ supply (pairs i j).1 (pairs i j).2 = true := by
  decide +kernel

def minor : PlanarV2.K4Minor supply where
  branch := branches
  connected := branch_connected
  disjoint := by
    intro i j hij v hv
    exact of_decide_eq_true (List.all_eq_true.mp (disjoint_checked i j hij) v hv)
  touching := by
    intro i j hij
    exact ⟨_,_,touching_checked i j hij⟩


end ThreeFansUnit.Bipartite374

