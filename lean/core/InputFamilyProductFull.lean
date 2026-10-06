import InputFamilyProductCode

/-!
# The actual HWZ product causal code

The code below is assembled from real inner-copy schedules and bidirectional
cut-path schedules. Session equivalences account for every directed channel
of every outer copy. `composeThrough` then constructs the full causal schedule
for all outer rounds. No correctness or causality field is a hypothesis about
the resulting product code, and high girth is not needed by this coding step.
-/

namespace LiLi.InputFamily

noncomputable def productCode {V E I W E₂ : Type*} [Fintype E] [Fintype I]
    (outerGraph : EdgeGraph V E) (F : Set E) {d k : ℕ}
    (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F)
    (innerGraph : EdgeGraph ((Fin k × Bool) ⊕ W) E₂)
    (A T : ℕ) (source sink : I → V)
    (outerCode : CausalBinaryCode outerGraph source sink T)
    (innerCode : CausalBinaryCode innerGraph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalBinaryCode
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

noncomputable def sharedProductCode {V E I W E₂ : Type*} [Fintype E] [Fintype I]
    (outerGraph : EdgeGraph V E) (F : Set E) {d k : ℕ}
    (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F)
    (innerGraph : EdgeGraph ((Fin k × Bool) ⊕ W) E₂)
    (A T : ℕ) (source sink : I → V)
    (outerCode : CausalBinaryCode outerGraph source sink T)
    (innerCode : CausalBinaryCode innerGraph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (A + 1)) :=
  (productCode outerGraph F B arcIndex innerGraph A T source sink outerCode innerCode).serialize

theorem sharedProductCode_shared {V E I W E₂ : Type*} [Fintype E] [Fintype I]
    (outerGraph : EdgeGraph V E) (F : Set E) {d k : ℕ}
    (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F)
    (innerGraph : EdgeGraph ((Fin k × Bool) ⊕ W) E₂)
    (A T : ℕ) (source sink : I → V)
    (outerCode : CausalBinaryCode outerGraph source sink T)
    (innerCode : CausalBinaryCode innerGraph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (A + 1)) :
    (sharedProductCode outerGraph F B arcIndex innerGraph A T source sink outerCode innerCode).SharedCapacity :=
  (productCode outerGraph F B arcIndex innerGraph A T source sink outerCode innerCode).serialize_shared

#print axioms productCode
#print axioms sharedProductCode_shared

end LiLi.InputFamily
