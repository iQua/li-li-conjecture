import UnitWidthLiftData
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxHeartbeats 0
set_option maxRecDepth 16000
private theorem baseParentProof : ∀ i : Fin 24, 0 < i.val → liftedBasePar i.val < i.val := by decide
private theorem baseTopProof : ∀ v : Fin 27, liftedBaseTop v < 24 ∧ v ∈ liftedBaseBag (liftedBaseTop v) := by decide
private theorem baseTopLeProof : ∀ (i : Fin 24) (v : Fin 27), v ∈ liftedBaseBag i.val → liftedBaseTop v ≤ i.val := by decide
private theorem baseUpProof : ∀ (i : Fin 24) (v : Fin 27), v ∈ liftedBaseBag i.val → i.val ≠ liftedBaseTop v → v ∈ liftedBaseBag (liftedBasePar i.val) := by decide
theorem baseWidthProof : ∀ i : Fin 24, (liftedBaseBag i.val).length ≤ 4 := by decide

def noRetainedEdges : Graph 27 := fun _ _ => false

def baseDecomposition : Decomposition noRetainedEdges where
  m := 24
  bag := liftedBaseBag
  parent := liftedBasePar
  top := liftedBaseTop
  parent_lt := fun hp hi => baseParentProof ⟨_,hi⟩ hp
  top_mem := baseTopProof
  top_le := fun hi hv => baseTopLeProof ⟨_,hi⟩ _ hv
  up := fun hi hv hne => baseUpProof ⟨_,hi⟩ _ hv hne
  edge := by
    intro u v he
    cases he


end ThreeFansUnit.Bipartite374

