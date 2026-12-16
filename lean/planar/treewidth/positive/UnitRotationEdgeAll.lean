import UnitRotationEdge0
import UnitRotationEdge1
import UnitRotationEdge2
import UnitRotationEdge3
import UnitRotationEdge4
import UnitRotationEdge5
import UnitRotationEdge6
import UnitRotationEdge7
import UnitRotationEdge8
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem casesBlocks : ∀ i : Fin 36, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by decide
theorem actualAllEdge : ∀ j < 574, actualRotation.checksEdge j = true := by
  apply coverChecks (blocks := 36) _ (by decide : 574 ≤ 36*16)
  intro b
  rcases casesBlocks b with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst b
  · exact rotationEdgeBlock0
  · exact rotationEdgeBlock1
  · exact rotationEdgeBlock2
  · exact rotationEdgeBlock3
  · exact rotationEdgeBlock4
  · exact rotationEdgeBlock5
  · exact rotationEdgeBlock6
  · exact rotationEdgeBlock7
  · exact rotationEdgeBlock8
  · exact rotationEdgeBlock9
  · exact rotationEdgeBlock10
  · exact rotationEdgeBlock11
  · exact rotationEdgeBlock12
  · exact rotationEdgeBlock13
  · exact rotationEdgeBlock14
  · exact rotationEdgeBlock15
  · exact rotationEdgeBlock16
  · exact rotationEdgeBlock17
  · exact rotationEdgeBlock18
  · exact rotationEdgeBlock19
  · exact rotationEdgeBlock20
  · exact rotationEdgeBlock21
  · exact rotationEdgeBlock22
  · exact rotationEdgeBlock23
  · exact rotationEdgeBlock24
  · exact rotationEdgeBlock25
  · exact rotationEdgeBlock26
  · exact rotationEdgeBlock27
  · exact rotationEdgeBlock28
  · exact rotationEdgeBlock29
  · exact rotationEdgeBlock30
  · exact rotationEdgeBlock31
  · exact rotationEdgeBlock32
  · exact rotationEdgeBlock33
  · exact rotationEdgeBlock34
  · exact rotationEdgeBlock35

end ThreeFansUnit.Bipartite374

