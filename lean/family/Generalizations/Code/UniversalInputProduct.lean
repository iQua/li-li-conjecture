import Generalizations.Code.IntegralComposition
import Generalizations.Code.IntegralRelabel
import InputFamilyProductCode
import InputFamilyProductFull

/-!
# A genuine universal integer code for the physical HWZ product

Private cut paths and all inner copies execute on their actual edge identities.
The complete outer-round simulation uses real duplex transport schedules and
exact row substitution. No composed-code correctness is an assumption.
-/

namespace LiLi.Generalizations.Code.UniversalInputProduct

open LiLi.InputFamily
open scoped BigOperators

noncomputable def bidirectionalLineCode (A : ℕ) :
    CausalIntegralDuplexCode (lineGraph A) (lineSource A) (lineSink A) (A + 1) := by
  classical
  let n := Fintype.card (Bool × Fin (A + 1))
  let ε : Fin n ≃ Bool × Fin (A + 1) := (Fintype.equivFin _).symm
  let tm : Fin n → Fin (A + 1) := fun e => (ε e).2
  let ed : Fin n → Fin (A + 1) := fun e => lineEventEdge A (ε e).1 (ε e).2
  let dr : Fin n → Bool := fun e => (ε e).1
  let py : Fin n → IntegralForm.Row Bool := fun e => IntegralForm.basis (ε e).1
  let rcv : Fin n → Fin (A + 2) := fun e => (lineGraph A).endpoint (ed e) (!(dr e))
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    apply ε.injective
    exact Prod.ext (congrArg (fun z => z.2.2) h) (congrArg Prod.fst h)
  apply CausalIntegralDuplexCode.ofLocalKnowledge (lineGraph A) (lineSource A) (lineSink A)
    (A + 1) n tm ed dr py budget
  · intro e
    by_cases hj : (ε e).2.val = 0
    · have h := IntegralKnowledge.source_known (lineSource A) rcv (fun e => (tm e).val) py
        (ε e).1 (tm e).val
      simpa only [py, ed, dr, line_initial_sender A (ε e).1 (ε e).2 hj] using h
    · let p : Fin (A + 1) := ⟨(ε e).2.val - 1, by have := (ε e).2.isLt; omega⟩
      let ep : Fin n := ε.symm ((ε e).1, p)
      have htime : (tm ep).val < (tm e).val := by simp only [tm, ep, p, Equiv.apply_symm_apply]; omega
      have hr : rcv ep = (lineGraph A).endpoint (ed e) (dr e) := by
        simp only [rcv, ed, dr, ep, Equiv.apply_symm_apply]
        apply line_previous_receiver
        simp [p]
        omega
      have h := IntegralKnowledge.received_known (lineSource A) rcv (fun e => (tm e).val) py ep htime
      simpa [py, ep, hr] using h
  · intro b
    let e : Fin n := ε.symm (b, Fin.last A)
    have ht : (tm e).val < A + 1 := (tm e).isLt
    have hr : rcv e = lineSink A b := by
      simpa [rcv, ed, dr, e] using line_final_receiver A b
    have h := IntegralKnowledge.received_known (lineSource A) rcv (fun e => (tm e).val) py e ht
    simpa [py, e, hr] using h

noncomputable def physicalInnerParallelCode {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*}
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ)
    (C : CausalIntegralDuplexCode inner (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalIntegralDuplexCode (physicalProduct B arc harc cutEndpoint hcut inner A)
      (fun ri : Fin B.nRight × Fin k =>
        Sum.inl (innerEmbedding B arc ri.1 (Sum.inl (ri.2,false))))
      (fun ri : Fin B.nRight × Fin k =>
        Sum.inl (innerEmbedding B arc ri.1 (Sum.inl (ri.2,true)))) (A + 1) := by
  apply C.parallelOn (physicalProduct B arc harc cutEndpoint hcut inner A)
    (fun r v => Sum.inl (innerEmbedding B arc r v)) (fun r e => Sum.inr (r,e))
  · intro r e b
    rfl
  · intro re re' h
    exact Sum.inr.inj h


noncomputable def copiedCode {V E I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalIntegralDuplexCode G source sink T) :
    CausalIntegralDuplexCode (copiedGraph L G)
      (fun li : L × I => (li.1, source li.2))
      (fun li : L × I => (li.1, sink li.2)) T :=
  C.parallelOn (copiedGraph L G) (fun l v => (l,v)) (fun l e => (l,e))
    (fun _ _ _ => rfl) (fun _ _ h => h)

noncomputable def physicalCutParallelCode {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*} [Fintype F] [DecidableEq F]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ) :
    CausalIntegralDuplexCode (physicalProduct B arc harc cutEndpoint hcut inner A)
      (fun q : (Fin B.nLeft × F) × Bool => Sum.inl (Sum.inl (q.1.1, cutEndpoint q.1.2 q.2)))
      (fun q : (Fin B.nLeft × F) × Bool => Sum.inl (Sum.inl (q.1.1, cutEndpoint q.1.2 (!q.2))))
      (A + 1) := by
  let H := physicalProduct B arc harc cutEndpoint hcut inner A
  let host : (Fin B.nLeft × F) → Fin (A + 2) → PhysicalProductVertex B V W F A :=
    fun lf => cutPathVertex B cutEndpoint A lf.1 lf.2
  let em : (Fin B.nLeft × F) → Fin (A + 1) → PhysicalProductEdge B F E A :=
    fun lf j => Sum.inl (lf.1, lf.2, j)
  have he : ∀ lf j b, H.endpoint (em lf j) b = host lf ((lineGraph A).endpoint j b) := by
    intro lf j b
    cases b <;> rfl
  have hi : Function.Injective (fun q : (Fin B.nLeft × F) × Fin (A + 1) => em q.1 q.2) := by
    rintro ⟨⟨l,f⟩,j⟩ ⟨⟨l',f'⟩,j'⟩ h
    simpa [em, and_assoc] using h
  have code := (bidirectionalLineCode A).parallelOn H host em he hi
  exact code.withTerminals _ _
    (fun q => cutPath_lineSource B cutEndpoint A q.1.1 q.1.2 q.2)
    (fun q => cutPath_lineSource B cutEndpoint A q.1.1 q.1.2 (!q.2))


def sumLeftInsertion {I J : Type*} : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row (I ⊕ J) where
  toFun c := Sum.elim c (fun _ => 0)
  map_add' c d := by ext p; cases p <;> rfl
  map_smul' a c := by ext p; cases p <;> simp

def sumRightInsertion {I J : Type*} : IntegralForm.Row J →ₗ[ℤ] IntegralForm.Row (I ⊕ J) where
  toFun c := Sum.elim (fun _ => 0) c
  map_add' c d := by ext p; cases p <;> rfl
  map_smul' a c := by ext p; cases p <;> simp

@[simp] theorem sumLeftInsertion_basis {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) :
    sumLeftInsertion (J := J) (IntegralForm.basis i) = IntegralForm.basis (Sum.inl i) := by
  ext p
  cases p <;> simp [sumLeftInsertion,IntegralForm.basis]

@[simp] theorem sumRightInsertion_basis {I J : Type*} [DecidableEq I] [DecidableEq J] (j : J) :
    sumRightInsertion (I := I) (IntegralForm.basis j) = IntegralForm.basis (Sum.inr j) := by
  ext p
  cases p <;> simp [sumRightInsertion,IntegralForm.basis]

namespace Merge

/-- Simultaneously execute two actual codes on disjoint physical edge supports.
Their host vertices may overlap. Each ultimate input remains its own coordinate. -/
noncomputable def mergeDisjoint {V E I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : EdgeGraph V E} {source₁ sink₁ : I → V} {source₂ sink₂ : J → V} {T : ℕ}
    (C : CausalIntegralDuplexCode G source₁ sink₁ T) (D : CausalIntegralDuplexCode G source₂ sink₂ T)
    (hEdges : ∀ e p, C.edge e ≠ D.edge p) :
    CausalIntegralDuplexCode G (Sum.elim source₁ source₂) (Sum.elim sink₁ sink₂) T := by
  classical
  let Ev := Fin C.eventCount ⊕ Fin D.eventCount
  let n := Fintype.card Ev
  let ε : Fin n ≃ Ev := (Fintype.equivFin _).symm
  let tm : Fin n → Fin T := fun e => Sum.elim C.time D.time (ε e)
  let ed : Fin n → E := fun e => Sum.elim C.edge D.edge (ε e)
  let dr : Fin n → Bool := fun e => Sum.elim C.direction D.direction (ε e)
  let src := Sum.elim source₁ source₂
  let snk := Sum.elim sink₁ sink₂
  let py : Fin n → IntegralForm.Row (I ⊕ J) := fun e => Sum.elim
    (fun a => sumLeftInsertion (C.payloadRow a))
    (fun b => sumRightInsertion (D.payloadRow b)) (ε e)
  let rcv : Fin n → V := fun e => G.endpoint (ed e) (!(dr e))
  have runC := C.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    id 0 (fun e => ε.symm (Sum.inl e)) sumLeftInsertion
    (by intro e; simp [tm])
    (by intro e; simp [rcv, ed, dr])
    (by intro e; simp [py])
    (by
      intro i
      simpa [sumLeftInsertion_basis, src] using
        (IntegralKnowledge.source_known src rcv (fun e => (tm e).val) py (Sum.inl i) 0))
  have runD := D.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    id 0 (fun e => ε.symm (Sum.inr e)) sumRightInsertion
    (by intro e; simp [tm])
    (by intro e; simp [rcv, ed, dr])
    (by intro e; simp [py])
    (by
      intro i
      simpa [sumRightInsertion_basis, src] using
        (IntegralKnowledge.source_known src rcv (fun e => (tm e).val) py (Sum.inr i) 0))
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    have hed := congrArg (fun z => z.2.1) h
    cases he : ε e with
    | inl a =>
      cases hp : ε p with
      | inl b =>
        have hab := C.fullDuplexBudget (show
          (C.time a, C.edge a, C.direction a) = (C.time b, C.edge b, C.direction b) by
            simpa [tm, ed, dr, he, hp] using h)
        apply ε.injective
        simp [he, hp, hab]
      | inr b => exact (hEdges a b (by simpa [ed, he, hp] using hed)).elim
    | inr a =>
      cases hp : ε p with
      | inl b => exact (hEdges b a (by simpa [ed, he, hp] using hed.symm)).elim
      | inr b =>
        have hab := D.fullDuplexBudget (show
          (D.time a, D.edge a, D.direction a) = (D.time b, D.edge b, D.direction b) by
            simpa [tm, ed, dr, he, hp] using h)
        apply ε.injective
        simp [he, hp, hab]
  refine CausalIntegralDuplexCode.ofLocalKnowledge G src snk T n tm ed dr py budget ?_ ?_
  · intro e
    cases he : ε e with
    | inl a => simpa [py, tm, ed, dr, he] using runC.1 a
    | inr b => simpa [py, tm, ed, dr, he] using runD.1 b
  · intro i
    cases i with
    | inl i => simpa [sumLeftInsertion_basis, snk] using runC.2 i
    | inr i => simpa [sumRightInsertion_basis, snk] using runD.2 i

end Merge
noncomputable def physicalPhaseCodeRaw {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*} [Fintype F] [DecidableEq F]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ)
    (C : CausalIntegralDuplexCode inner (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalIntegralDuplexCode (physicalProduct B arc harc cutEndpoint hcut inner A)
      (Sum.elim
        (fun ri : Fin B.nRight × Fin k =>
          Sum.inl (innerEmbedding B arc ri.1 (Sum.inl (ri.2,false))))
        (fun q : (Fin B.nLeft × F) × Bool =>
          Sum.inl (Sum.inl (q.1.1, cutEndpoint q.1.2 q.2))))
      (Sum.elim
        (fun ri : Fin B.nRight × Fin k =>
          Sum.inl (innerEmbedding B arc ri.1 (Sum.inl (ri.2,true))))
        (fun q : (Fin B.nLeft × F) × Bool =>
          Sum.inl (Sum.inl (q.1.1, cutEndpoint q.1.2 (!q.2))))) (A + 1) := by
  apply Merge.mergeDisjoint
    (physicalInnerParallelCode B arc harc cutEndpoint hcut inner A C)
    (physicalCutParallelCode B arc harc cutEndpoint hcut inner A)
  intro e p h
  have hbad : false = true := congrArg Sum.isLeft h
  cases hbad

noncomputable def physicalPhaseCode {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*} [Fintype F] [DecidableEq F]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ)
    (C : CausalIntegralDuplexCode inner (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalIntegralDuplexCode (physicalProduct B arc harc cutEndpoint hcut inner A)
      (phaseSource B arc cutEndpoint A) (phaseSink B arc cutEndpoint A) (A + 1) :=
  (physicalPhaseCodeRaw B arc harc cutEndpoint hcut inner A C).withTerminals _ _
    (by rintro (⟨r,j⟩ | ⟨⟨l,f⟩,b⟩) <;> rfl)
    (by rintro (⟨r,j⟩ | ⟨⟨l,f⟩,b⟩) <;> rfl)

noncomputable def productCode {V E I W E₂ : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (outerGraph : EdgeGraph V E) (F : Set E) {d k : ℕ}
    (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F)
    (innerGraph : EdgeGraph ((Fin k × Bool) ⊕ W) E₂)
    (A T : ℕ) (source sink : I → V)
    (outerCode : CausalIntegralDuplexCode outerGraph source sink T)
    (innerCode : CausalIntegralDuplexCode innerGraph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalIntegralDuplexCode
      (physicalProduct B (directedArc outerGraph F arcIndex)
        (directedArc_loopless outerGraph F arcIndex)
        (fun f : {e : E // e ∈ F} => outerGraph.endpoint f.val)
        (fun f => outerGraph.loopless f.val) innerGraph A)
      (fun li : Fin B.nLeft × I => outerHost B A (li.1,source li.2))
      (fun li : Fin B.nLeft × I => outerHost B A (li.1,sink li.2))
      (T * (A + 1)) := by
  classical
  let arc := directedArc outerGraph F arcIndex
  let cutEndpoint : {e : E // e ∈ F} → Bool → V := fun f => outerGraph.endpoint f.val
  let H := physicalProduct B arc (directedArc_loopless outerGraph F arcIndex)
    cutEndpoint (fun f => outerGraph.loopless f.val) innerGraph A
  let σ := phaseSessionEquiv F B arcIndex
  let phase := physicalPhaseCode B arc (directedArc_loopless outerGraph F arcIndex)
    cutEndpoint (fun f => outerGraph.loopless f.val) innerGraph A innerCode
  let relabeled := phase.reindexSessions σ.symm
  let transport := relabeled.withTerminals
    (fun ed : (Fin B.nLeft × E) × Bool =>
      outerHost B A ((copiedGraph (Fin B.nLeft) outerGraph).endpoint ed.1 ed.2))
    (fun ed : (Fin B.nLeft × E) × Bool =>
      outerHost B A ((copiedGraph (Fin B.nLeft) outerGraph).endpoint ed.1 (!ed.2)))
    (by
      intro ed
      have h := phaseSource_alignment (W := W) outerGraph F B arcIndex A (σ.symm ed)
      simpa [σ,arc,cutEndpoint] using h)
    (by
      intro ed
      have h := phaseSink_alignment (W := W) outerGraph F B arcIndex A (σ.symm ed)
      simpa [σ,arc,cutEndpoint] using h)
  exact (copiedCode (L := Fin B.nLeft) outerCode).composeThrough
    H (outerHost B A) (A + 1) transport


#print axioms bidirectionalLineCode
#print axioms physicalPhaseCode
#print axioms productCode

end LiLi.Generalizations.Code.UniversalInputProduct
