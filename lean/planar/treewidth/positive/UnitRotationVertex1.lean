import UnitRotationData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem rotationVertexBlock5 : ∀ i : Fin 16, i.val + 80 < 374 → actualRotation.checksVertex (i.val + 80) = true := by decide

theorem rotationVertexBlock6 : ∀ i : Fin 16, i.val + 96 < 374 → actualRotation.checksVertex (i.val + 96) = true := by decide

theorem rotationVertexBlock7 : ∀ i : Fin 16, i.val + 112 < 374 → actualRotation.checksVertex (i.val + 112) = true := by decide

theorem rotationVertexBlock8 : ∀ i : Fin 16, i.val + 128 < 374 → actualRotation.checksVertex (i.val + 128) = true := by decide

theorem rotationVertexBlock9 : ∀ i : Fin 16, i.val + 144 < 374 → actualRotation.checksVertex (i.val + 144) = true := by decide
end ThreeFansUnit.Bipartite374

