import UnitRotationVertex0
import UnitRotationVertex1
import UnitRotationVertex2
import UnitRotationVertex3
import UnitRotationVertex4
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem casesBlocks : ∀ i : Fin 24, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by decide
theorem actualAllVertex : ∀ j < 374, actualRotation.checksVertex j = true := by
  apply coverChecks (blocks := 24) _ (by decide : 374 ≤ 24*16)
  intro b
  rcases casesBlocks b with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst b
  · exact rotationVertexBlock0
  · exact rotationVertexBlock1
  · exact rotationVertexBlock2
  · exact rotationVertexBlock3
  · exact rotationVertexBlock4
  · exact rotationVertexBlock5
  · exact rotationVertexBlock6
  · exact rotationVertexBlock7
  · exact rotationVertexBlock8
  · exact rotationVertexBlock9
  · exact rotationVertexBlock10
  · exact rotationVertexBlock11
  · exact rotationVertexBlock12
  · exact rotationVertexBlock13
  · exact rotationVertexBlock14
  · exact rotationVertexBlock15
  · exact rotationVertexBlock16
  · exact rotationVertexBlock17
  · exact rotationVertexBlock18
  · exact rotationVertexBlock19
  · exact rotationVertexBlock20
  · exact rotationVertexBlock21
  · exact rotationVertexBlock22
  · exact rotationVertexBlock23

end ThreeFansUnit.Bipartite374

