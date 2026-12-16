import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationVertexBlock10 : ∀ i : Fin 16, i.val + 160 < 374 → actualRotation.checksVertex (i.val + 160) = true := by decide

theorem rotationVertexBlock11 : ∀ i : Fin 16, i.val + 176 < 374 → actualRotation.checksVertex (i.val + 176) = true := by decide

theorem rotationVertexBlock12 : ∀ i : Fin 16, i.val + 192 < 374 → actualRotation.checksVertex (i.val + 192) = true := by decide

theorem rotationVertexBlock13 : ∀ i : Fin 16, i.val + 208 < 374 → actualRotation.checksVertex (i.val + 208) = true := by decide

theorem rotationVertexBlock14 : ∀ i : Fin 16, i.val + 224 < 374 → actualRotation.checksVertex (i.val + 224) = true := by decide
end ThreeFansUnit.Bipartite374

