import UnitFlowShape0
import UnitFlowShape1
import UnitFlowShape2
import UnitFlowShape3
import UnitFlowShape4
import UnitMatchBridge
import UnitWidthLiftChunk
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem checkedShape : data.matching.all validPathShape = true := by
  have h : data.matching.length ≤ 0 + 18 * 16 := by decide
  have cs : ∀ (i : Fin 18), i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by decide
  have each : ∀ (i : Fin 18), ((data.matching.drop (0+i.val*16)).take 16).all validPathShape = true := by
    intro i
    rcases cs i with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst i
    · exact flowShape0
    · exact flowShape1
    · exact flowShape2
    · exact flowShape3
    · exact flowShape4
    · exact flowShape5
    · exact flowShape6
    · exact flowShape7
    · exact flowShape8
    · exact flowShape9
    · exact flowShape10
    · exact flowShape11
    · exact flowShape12
    · exact flowShape13
    · exact flowShape14
    · exact flowShape15
    · exact flowShape16
    · exact flowShape17
  exact attach_all_chunks validPathShape data.matching 18 0 h each
#print axioms checkedShape
end ThreeFansUnit.Bipartite374
