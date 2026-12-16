import UnitWidthLiftExact
import UnitRotationExact
import PlanarRotationSemantics

namespace ThreeFansUnit.Bipartite374
open PlanarV2

theorem structuralCertificate :
    WidthExactlyThree (graphOf 374 (links.map fun e => (e.u,e.v))) ∧
    (∃ r : RotationData, r.physical = links.map (fun e => (e.u,e.v)) ∧
      r.vertexCount = 374 ∧ r.faceCount = 202 ∧ SphericalRotation r) :=
  ⟨actualLinks_width_exactly_three,sphericalRotationForActualLinks⟩

theorem actualRootComponent (i : Nat) (hi : i < 374) :
    InRootComponent actualRotation i := actualSphericalRotation.root_reachable hi

theorem actualVertexRotationSlots :
    ((List.range 374).map (fun i => (actualRotation.vertexCycle i).size)).sum = 1148 :=
  actualSphericalRotation.rotation_slot_count

theorem actualFaceRotationSlots :
    ((List.range 202).map (fun i => (actualRotation.faceCycle i).size)).sum = 1148 :=
  actualSphericalRotation.face_slot_count

#print axioms structuralCertificate
#print axioms actualRootComponent
#print axioms actualVertexRotationSlots
#print axioms actualFaceRotationSlots
end ThreeFansUnit.Bipartite374

