import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationFaceBlock12 : ∀ i : Fin 16, i.val + 192 < 202 → actualRotation.checksFace (i.val + 192) = true := by decide
end ThreeFansUnit.Bipartite374

