import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationVertexBlock0 : ∀ i : Fin 16, i.val + 0 < 374 → actualRotation.checksVertex (i.val + 0) = true := by decide

theorem rotationVertexBlock1 : ∀ i : Fin 16, i.val + 16 < 374 → actualRotation.checksVertex (i.val + 16) = true := by decide

theorem rotationVertexBlock2 : ∀ i : Fin 16, i.val + 32 < 374 → actualRotation.checksVertex (i.val + 32) = true := by decide

theorem rotationVertexBlock3 : ∀ i : Fin 16, i.val + 48 < 374 → actualRotation.checksVertex (i.val + 48) = true := by decide

theorem rotationVertexBlock4 : ∀ i : Fin 16, i.val + 64 < 374 → actualRotation.checksVertex (i.val + 64) = true := by decide
end ThreeFansUnit.Bipartite374

