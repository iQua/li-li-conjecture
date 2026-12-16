import UnitRotationEdgeAll
import UnitRotationVertexAll
import UnitRotationFaceAll
import UnitRotationDartAll
import UnitRotationTreeAll
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem actualSphericalRotation : SphericalRotation actualRotation where
  nonempty := by decide
  size := by decide
  euler := by decide
  vertexLimits := by decide
  faceLimits := by decide
  checkedPhysicalEdges := actualAllEdge
  vertexCycles := actualAllVertex
  faceCycles := actualAllFace
  dartCover := actualAllDart
  connected := actualAllTree

theorem actualRotationLinks :
    actualRotation.physical = links.map (fun e => (e.u,e.v)) := by rfl

theorem sphericalRotationForActualLinks :
    ∃ r : RotationData, r.physical = links.map (fun e => (e.u,e.v)) ∧
      r.vertexCount = 374 ∧ r.faceCount = 202 ∧ SphericalRotation r :=
  ⟨actualRotation,actualRotationLinks,rfl,rfl,actualSphericalRotation⟩

#print axioms sphericalRotationForActualLinks

end ThreeFansUnit.Bipartite374

