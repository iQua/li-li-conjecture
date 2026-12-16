import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationVertexBlock20 : ∀ i : Fin 16, i.val + 320 < 374 → actualRotation.checksVertex (i.val + 320) = true := by decide

theorem rotationVertexBlock21 : ∀ i : Fin 16, i.val + 336 < 374 → actualRotation.checksVertex (i.val + 336) = true := by decide

theorem rotationVertexBlock22 : ∀ i : Fin 16, i.val + 352 < 374 → actualRotation.checksVertex (i.val + 352) = true := by decide

theorem rotationVertexBlock23 : ∀ i : Fin 16, i.val + 368 < 374 → actualRotation.checksVertex (i.val + 368) = true := by decide
end ThreeFansUnit.Bipartite374

