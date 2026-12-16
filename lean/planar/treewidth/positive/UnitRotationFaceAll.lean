import UnitRotationFace0
import UnitRotationFace1
import UnitRotationFace2
import UnitRotationFace3
import UnitRotationFace4
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem casesBlocks : ∀ i : Fin 13, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by decide
theorem actualAllFace : ∀ j < 202, actualRotation.checksFace j = true := by
  apply coverChecks (blocks := 13) _ (by decide : 202 ≤ 13*16)
  intro b
  rcases casesBlocks b with q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst b
  · exact rotationFaceBlock0
  · exact rotationFaceBlock1
  · exact rotationFaceBlock2
  · exact rotationFaceBlock3
  · exact rotationFaceBlock4
  · exact rotationFaceBlock5
  · exact rotationFaceBlock6
  · exact rotationFaceBlock7
  · exact rotationFaceBlock8
  · exact rotationFaceBlock9
  · exact rotationFaceBlock10
  · exact rotationFaceBlock11
  · exact rotationFaceBlock12

end ThreeFansUnit.Bipartite374

