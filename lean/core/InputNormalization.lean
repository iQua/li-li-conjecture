import InputFamilyProductCode
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin

/-!
# Canonical terminal coordinates for finite input instances

An actual finite instance is relabelled by equivalences. The physical edge
identities, cut set, duration and exact code are retained; source/sink terminals
become `(Fin k × Bool) ⊕ W`, as required by the concrete product constructor.
-/
namespace LiLi.InputNormalization

open LiLi.InputFamily

section VertexTransport
variable {V W E I : Type*} [Fintype I]

def relabelGraph (G : EdgeGraph V E) (e : W ≃ V) : EdgeGraph W E where
  endpoint a b := e.symm (G.endpoint a b)
  loopless a h := G.loopless a (e.symm.injective h)

theorem deleted_adj (G : EdgeGraph V E) (e : W ≃ V) (F : Set E) (u v : W) :
    ((relabelGraph G e).deleted F).Adj u v ↔ (G.deleted F).Adj (e u) (e v) := by
  simp only [EdgeGraph.deleted, relabelGraph, Equiv.symm_apply_eq]

noncomputable def deletedIso (G : EdgeGraph V E) (e : W ≃ V) (F : Set E) :
    (relabelGraph G e).deleted F ≃g G.deleted F where
  toEquiv := e
  map_rel_iff' := by intro a b; exact (deleted_adj G e F a b).symm

noncomputable def codeRelabelVertices {G : EdgeGraph V E} {s t : I → V} {T : ℕ}
    (C : CausalBinaryCode G s t T) (e : W ≃ V) :
    CausalBinaryCode (relabelGraph G e) (e.symm ∘ s) (e.symm ∘ t) T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payload := C.payload
  source_local a i h := congrArg e.symm (C.source_local a i h)
  predecessor_local a p h := ⟨congrArg e.symm (C.predecessor_local a p h).1,
    (C.predecessor_local a p h).2⟩
  payload_equation := C.payload_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local i j h := congrArg e.symm (C.decoder_source_local i j h)
  decoder_event_local i a h := congrArg e.symm (C.decoder_event_local i a h)
  exact_decoder := C.exact_decoder
  fullDuplexBudget := C.fullDuplexBudget

theorem codeRelabelVertices_shared {G : EdgeGraph V E} {s t : I → V} {T : ℕ}
    (C : CausalBinaryCode G s t T) (e : W ≃ V) (h : C.SharedCapacity) :
    (codeRelabelVertices C e).SharedCapacity := h

end VertexTransport

variable (D : FiniteInput)

noncomputable def terminalFin (p : Fin (Fintype.card D.I) × Bool) : D.V :=
  D.terminal ((Fintype.equivFin D.I).symm p.1, p.2)

theorem terminalFin_injective : Function.Injective (terminalFin D) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := D.terminals_injective h
  simp only [Prod.mk.injEq] at he
  exact Prod.ext ((Fintype.equivFin D.I).symm.injective he.1) he.2

abbrev Other := {v : D.V // v ∉ Set.range (terminalFin D)}
abbrev NormalizedVertex := (Fin (Fintype.card D.I) × Bool) ⊕ Other D

noncomputable instance normalizedFintype : Fintype (NormalizedVertex D) := by
  classical
  infer_instance

noncomputable def vertexEquiv : NormalizedVertex D ≃ D.V := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (terminalFin D) (terminalFin_injective D))
    (Equiv.refl (Other D))).trans (Equiv.Set.sumCompl (Set.range (terminalFin D)))

@[simp] theorem vertexEquiv_terminal (p : Fin (Fintype.card D.I) × Bool) :
    vertexEquiv D (Sum.inl p) = terminalFin D p := rfl

@[simp] theorem vertexEquiv_symm_terminal (p : Fin (Fintype.card D.I) × Bool) :
    (vertexEquiv D).symm (terminalFin D p) = Sum.inl p := by
  exact (vertexEquiv D).symm_apply_apply (Sum.inl p)

noncomputable def normalizedGraph : EdgeGraph (NormalizedVertex D) D.E :=
  relabelGraph D.graph (vertexEquiv D)

noncomputable def normalizedCode :
    CausalBinaryCode (normalizedGraph D)
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) D.time := by
  classical
  let C := D.code.reindexSessions (Fintype.equivFin D.I).symm
  let C' := codeRelabelVertices C (vertexEquiv D)
  exact C'.withTerminals (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true))
    (by intro i; exact vertexEquiv_symm_terminal D (i,false))
    (by intro i; exact vertexEquiv_symm_terminal D (i,true))

theorem normalized_connected : ((normalizedGraph D).deleted ∅).Connected :=
  (deletedIso D.graph (vertexEquiv D) ∅).connected_iff.mpr D.connected

theorem normalized_distance (b : ℕ)
    (h : D.graph.OwnPairDistanceAtLeast (D.cut : Set D.E)
      (fun i => D.terminal (i,false)) (fun i => D.terminal (i,true)) b) :
    (normalizedGraph D).OwnPairDistanceAtLeast (D.cut : Set D.E)
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) b := by
  intro i p
  let e := deletedIso D.graph (vertexEquiv D) (D.cut : Set D.E)
  let q := p.map e.toHom
  have hq := h ((Fintype.equivFin D.I).symm i) q
  exact hq.trans_eq (SimpleGraph.Walk.length_map e.toHom p)

noncomputable def normalize : FiniteInput := by
  classical
  exact {
    V := NormalizedVertex D
    E := D.E
    I := Fin (Fintype.card D.I)
    graph := normalizedGraph D
    terminal := Sum.inl
    terminals_injective := Sum.inl_injective
    cut := D.cut
    cut_nonempty := D.cut_nonempty
    connected := normalized_connected D
    time := D.time
    code := normalizedCode D }

@[simp] theorem normalize_time : (normalize D).time = D.time := rfl
@[simp] theorem normalize_cut_card : (normalize D).cut.card = D.cut.card := rfl
@[simp] theorem normalize_session_card : Fintype.card (normalize D).I = Fintype.card D.I :=
  Fintype.card_fin _
@[simp] theorem normalize_edge_card : Fintype.card (normalize D).E = Fintype.card D.E := rfl

theorem normalize_hasParameters (h : ℕ) (r : ℚ) (hp : D.HasParameters h r) :
    (normalize D).HasParameters h r := by
  refine ⟨hp.1, normalized_distance D (deletedDistance h) hp.2.1, ?_⟩
  simpa using hp.2.2

#print axioms normalizedCode
#print axioms normalized_distance
#print axioms normalize_hasParameters

end LiLi.InputNormalization
