import InputFamilyProduct

/-!
# Concrete transport along private cut paths and disjoint-code merging

The line protocol below has actual chronological events in both directions.
Its payloads are justified at each sender by the previous received event;
correct delivery is derived, not inserted as a transport hypothesis.
-/

namespace LiLi.InputFamily

def lineEndpoint (A : ℕ) (e : Fin (A + 1)) (b : Bool) : Fin (A + 2) :=
  if b then e.succ else e.castSucc

def lineGraph (A : ℕ) : EdgeGraph (Fin (A + 2)) (Fin (A + 1)) where
  endpoint := lineEndpoint A
  loopless := by
    intro e h
    have hv := congrArg Fin.val h
    simp [lineEndpoint] at hv

def lineSource (A : ℕ) (b : Bool) : Fin (A + 2) :=
  if b then Fin.last (A + 1) else 0

def lineSink (A : ℕ) (b : Bool) : Fin (A + 2) := lineSource A (!b)

def lineEventEdge (A : ℕ) (b : Bool) (j : Fin (A + 1)) : Fin (A + 1) :=
  if b then j.rev else j

theorem line_initial_sender (A : ℕ) (b : Bool) (j : Fin (A + 1)) (hj : j.val = 0) :
    (lineGraph A).endpoint (lineEventEdge A b j) b = lineSource A b := by
  apply Fin.ext
  cases b <;> simp [lineGraph, lineEndpoint, lineEventEdge, lineSource, Fin.val_rev, hj]

theorem line_previous_receiver (A : ℕ) (b : Bool) (j p : Fin (A + 1))
    (hp : p.val + 1 = j.val) :
    (lineGraph A).endpoint (lineEventEdge A b p) (!b) =
      (lineGraph A).endpoint (lineEventEdge A b j) b := by
  apply Fin.ext
  cases b <;> simp [lineGraph, lineEndpoint, lineEventEdge, Fin.val_rev] <;> omega

theorem line_final_receiver (A : ℕ) (b : Bool) :
    (lineGraph A).endpoint (lineEventEdge A b (Fin.last A)) (!b) = lineSink A b := by
  apply Fin.ext
  cases b <;> simp [lineGraph, lineEndpoint, lineEventEdge, lineSource, lineSink, Fin.val_rev]

/-- Both endpoint bits are forwarded simultaneously, using full-duplex unit capacity. -/
noncomputable def bidirectionalLineCode (A : ℕ) :
    CausalBinaryCode (lineGraph A) (lineSource A) (lineSink A) (A + 1) := by
  classical
  let n := Fintype.card (Bool × Fin (A + 1))
  let ε : Fin n ≃ Bool × Fin (A + 1) := (Fintype.equivFin _).symm
  let tm : Fin n → Fin (A + 1) := fun e => (ε e).2
  let ed : Fin n → Fin (A + 1) := fun e => lineEventEdge A (ε e).1 (ε e).2
  let dr : Fin n → Bool := fun e => (ε e).1
  let py : Fin n → LinearForm Bool := fun e => LinearMap.proj (ε e).1
  let rcv : Fin n → Fin (A + 2) := fun e => (lineGraph A).endpoint (ed e) (!(dr e))
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    apply ε.injective
    exact Prod.ext (congrArg (fun z => z.2.2) h) (congrArg Prod.fst h)
  apply CausalBinaryCode.ofLocalKnowledge (lineGraph A) (lineSource A) (lineSink A)
    (A + 1) n tm ed dr py budget
  · intro e
    by_cases hj : (ε e).2.val = 0
    · have h := localKnowledge_source (lineSource A) rcv (fun e => (tm e).val) py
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
      have h := localKnowledge_received (lineSource A) rcv (fun e => (tm e).val) py ep htime
      simpa [py, ep, hr] using h
  · intro b
    let e : Fin n := ε.symm (b, Fin.last A)
    have ht : (tm e).val < A + 1 := (tm e).isLt
    have hr : rcv e = lineSink A b := by
      simpa [rcv, ed, dr, e] using line_final_receiver A b
    have h := localKnowledge_received (lineSource A) rcv (fun e => (tm e).val) py e ht
    simpa [py, e, hr] using h

theorem cutPath_lineSource {d k : ℕ} (B : ColoredCover d k)
    {V W F : Type*} (cutEndpoint : F → Bool → V) (A : ℕ)
    (l : Fin B.nLeft) (f : F) (b : Bool) :
    cutPathVertex (W := W) B cutEndpoint A l f (lineSource A b) =
      Sum.inl (Sum.inl (l, cutEndpoint f b)) := by
  cases b <;> simp [lineSource, cutPathVertex]

/-- Change extensionally equal terminal presentations without changing any event field. -/
def CausalBinaryCode.withTerminals {V E I : Type*} [Fintype I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (source' sink' : I → V)
    (hs : ∀ i, source i = source' i) (ht : ∀ i, sink i = sink' i) :
    CausalBinaryCode G source' sink' T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payload := C.payload
  source_local e i h := (hs i).symm.trans (C.source_local e i h)
  predecessor_local := C.predecessor_local
  payload_equation := C.payload_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local i j h := (hs j).symm.trans ((C.decoder_source_local i j h).trans (ht i))
  decoder_event_local i e h := (C.decoder_event_local i e h).trans (ht i)
  exact_decoder := C.exact_decoder
  fullDuplexBudget := C.fullDuplexBudget

/-- All private cut paths forward both endpoint payloads on their own edge identities. -/
noncomputable def physicalCutParallelCode {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*} [Fintype F]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ) :
    CausalBinaryCode (physicalProduct B arc harc cutEndpoint hcut inner A)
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

#print axioms bidirectionalLineCode
#print axioms physicalCutParallelCode

def sumLeftProjection {I J : Type*} : ((I ⊕ J) → Bit) →ₗ[Bit] (I → Bit) :=
  LinearMap.pi (fun i => LinearMap.proj (Sum.inl i))

def sumRightProjection {I J : Type*} : ((I ⊕ J) → Bit) →ₗ[Bit] (J → Bit) :=
  LinearMap.pi (fun j => LinearMap.proj (Sum.inr j))

namespace CausalBinaryCode

/-- Simultaneously execute two actual codes on disjoint physical edge supports.
Their host vertices may overlap. Each ultimate input remains its own coordinate. -/
noncomputable def mergeDisjoint {V E I J : Type*} [Fintype I] [Fintype J]
    {G : EdgeGraph V E} {source₁ sink₁ : I → V} {source₂ sink₂ : J → V} {T : ℕ}
    (C : CausalBinaryCode G source₁ sink₁ T) (D : CausalBinaryCode G source₂ sink₂ T)
    (hEdges : ∀ e p, C.edge e ≠ D.edge p) :
    CausalBinaryCode G (Sum.elim source₁ source₂) (Sum.elim sink₁ sink₂) T := by
  classical
  let Ev := Fin C.eventCount ⊕ Fin D.eventCount
  let n := Fintype.card Ev
  let ε : Fin n ≃ Ev := (Fintype.equivFin _).symm
  let tm : Fin n → Fin T := fun e => Sum.elim C.time D.time (ε e)
  let ed : Fin n → E := fun e => Sum.elim C.edge D.edge (ε e)
  let dr : Fin n → Bool := fun e => Sum.elim C.direction D.direction (ε e)
  let src := Sum.elim source₁ source₂
  let snk := Sum.elim sink₁ sink₂
  let py : Fin n → LinearForm (I ⊕ J) := fun e => Sum.elim
    (fun a => (C.payload a).comp sumLeftProjection)
    (fun b => (D.payload b).comp sumRightProjection) (ε e)
  let rcv : Fin n → V := fun e => G.endpoint (ed e) (!(dr e))
  have runC := C.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    id 0 (fun e => ε.symm (Sum.inl e)) sumLeftProjection
    (by intro e; simp [tm])
    (by intro e; simp [rcv, ed, dr])
    (by intro e; simp [py])
    (by
      intro i
      simpa [sumLeftProjection, src] using
        (localKnowledge_source src rcv (fun e => (tm e).val) py (Sum.inl i) 0))
  have runD := D.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    id 0 (fun e => ε.symm (Sum.inr e)) sumRightProjection
    (by intro e; simp [tm])
    (by intro e; simp [rcv, ed, dr])
    (by intro e; simp [py])
    (by
      intro i
      simpa [sumRightProjection, src] using
        (localKnowledge_source src rcv (fun e => (tm e).val) py (Sum.inr i) 0))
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
  refine CausalBinaryCode.ofLocalKnowledge G src snk T n tm ed dr py budget ?_ ?_
  · intro e
    cases he : ε e with
    | inl a => simpa [py, tm, ed, dr, he] using runC.1 a
    | inr b => simpa [py, tm, ed, dr, he] using runD.1 b
  · intro i
    cases i with
    | inl i => simpa [sumLeftProjection, snk] using runC.2 i
    | inr i => simpa [sumRightProjection, snk] using runD.2 i

end CausalBinaryCode

#print axioms CausalBinaryCode.mergeDisjoint

/-- The entire actual product-phase transport: all inner copies and all private
cut paths run together. Disjoint edge constructors prove the shared physical
schedule is compatible, despite overlapping interface hosts. -/
noncomputable def physicalPhaseCodeRaw {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*} [Fintype F]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ)
    (C : CausalBinaryCode inner (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalBinaryCode (physicalProduct B arc harc cutEndpoint hcut inner A)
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
  apply CausalBinaryCode.mergeDisjoint
    (physicalInnerParallelCode B arc harc cutEndpoint hcut inner A C)
    (physicalCutParallelCode B arc harc cutEndpoint hcut inner A)
  intro e p h
  have hbad : false = true := congrArg Sum.isLeft h
  cases hbad

noncomputable def physicalPhaseCode {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*} [Fintype F]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ)
    (C : CausalBinaryCode inner (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalBinaryCode (physicalProduct B arc harc cutEndpoint hcut inner A)
      (phaseSource B arc cutEndpoint A) (phaseSink B arc cutEndpoint A) (A + 1) :=
  (physicalPhaseCodeRaw B arc harc cutEndpoint hcut inner A C).withTerminals _ _
    (by rintro (⟨r,j⟩ | ⟨⟨l,f⟩,b⟩) <;> rfl)
    (by rintro (⟨r,j⟩ | ⟨⟨l,f⟩,b⟩) <;> rfl)

#print axioms physicalPhaseCode

end LiLi.InputFamily
