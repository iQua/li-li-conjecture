import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationVertexBlock15 : ∀ i : Fin 16, i.val + 240 < 374 → actualRotation.checksVertex (i.val + 240) = true := by decide

theorem rotationVertexBlock16 : ∀ i : Fin 16, i.val + 256 < 374 → actualRotation.checksVertex (i.val + 256) = true := by decide

theorem rotationVertexBlock17 : ∀ i : Fin 16, i.val + 272 < 374 → actualRotation.checksVertex (i.val + 272) = true := by decide

theorem rotationVertexBlock18 : ∀ i : Fin 16, i.val + 288 < 374 → actualRotation.checksVertex (i.val + 288) = true := by decide

theorem rotationVertexBlock19 : ∀ i : Fin 16, i.val + 304 < 374 → actualRotation.checksVertex (i.val + 304) = true := by decide
end ThreeFansUnit.Bipartite374

