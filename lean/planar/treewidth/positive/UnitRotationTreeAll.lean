import UnitRotationTree0
import UnitRotationTree1
import UnitRotationTree2
import UnitRotationTree3
import UnitRotationTree4
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem casesBlocks : ∀ i : Fin 24, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by decide
theorem actualAllTree : ∀ j < 374, actualRotation.checksTree j = true := by
  apply coverChecks (blocks := 24) _ (by decide : 374 ≤ 24*16)
  intro b
  rcases casesBlocks b with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst b
  · exact rotationTreeBlock0
  · exact rotationTreeBlock1
  · exact rotationTreeBlock2
  · exact rotationTreeBlock3
  · exact rotationTreeBlock4
  · exact rotationTreeBlock5
  · exact rotationTreeBlock6
  · exact rotationTreeBlock7
  · exact rotationTreeBlock8
  · exact rotationTreeBlock9
  · exact rotationTreeBlock10
  · exact rotationTreeBlock11
  · exact rotationTreeBlock12
  · exact rotationTreeBlock13
  · exact rotationTreeBlock14
  · exact rotationTreeBlock15
  · exact rotationTreeBlock16
  · exact rotationTreeBlock17
  · exact rotationTreeBlock18
  · exact rotationTreeBlock19
  · exact rotationTreeBlock20
  · exact rotationTreeBlock21
  · exact rotationTreeBlock22
  · exact rotationTreeBlock23

end ThreeFansUnit.Bipartite374

