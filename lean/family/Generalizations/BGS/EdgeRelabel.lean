import Generalizations.BGS.CanonicalTerminals

/-! Physical edge identity reindexing for actual graph/code iteration. -/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily LiLi.Generalizations.Code

variable {V E F : Type*} (G : EdgeGraph V E) (σ : F ≃ E)

def edgeRelabelGraph : EdgeGraph V F where
  endpoint e b := G.endpoint (σ e) b
  loopless e := G.loopless (σ e)

@[simp] theorem edgeRelabel_adj (u v : V) :
    ((edgeRelabelGraph G σ).deleted ∅).Adj u v ↔ (G.deleted ∅).Adj u v := by
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨σ e,by simp,h⟩
  · rintro ⟨e,he,h⟩
    refine ⟨σ.symm e,by simp,?_⟩
    simpa only [edgeRelabelGraph,Equiv.apply_symm_apply] using h

def edgeRelabelIso : (edgeRelabelGraph G σ).deleted ∅ ≃g G.deleted ∅ where
  toEquiv := Equiv.refl V
  map_rel_iff' := by intro u v; exact (edgeRelabel_adj G σ u v).symm

def edgeRelabelCode {I : Type*} [Fintype I] [DecidableEq I]
    {s t : I → V} {T : ℕ} (C : CausalIntegralCode G s t T) :
    CausalIntegralCode (edgeRelabelGraph G σ) s t T where
  eventCount := C.eventCount
  time := C.time
  edge e := σ.symm (C.edge e)
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payloadRow := C.payloadRow
  source_local e i h := by
    simpa only [edgeRelabelGraph,Equiv.apply_symm_apply] using C.source_local e i h
  predecessor_local e p h := by
    simpa only [edgeRelabelGraph,Equiv.apply_symm_apply] using C.predecessor_local e p h
  payload_row_equation := C.payload_row_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local := C.decoder_source_local
  decoder_event_local i e h := by
    simpa only [edgeRelabelGraph,Equiv.apply_symm_apply] using C.decoder_event_local i e h
  exact_decoder_row := C.exact_decoder_row
  shared := by
    intro e p h
    apply C.shared
    exact Prod.ext (congrArg (fun z : Fin T × F => z.1) h)
      (σ.symm.injective (congrArg Prod.snd h))

theorem edgeRelabelCode_bijective {I : Type*} [Fintype I] [DecidableEq I]
    {s t : I → V} {T : ℕ} (C : CausalIntegralCode G s t T)
    (h : Function.Bijective C.edge) : Function.Bijective (edgeRelabelCode G σ C).edge :=
  σ.symm.bijective.comp h

theorem edgeRelabelCode_direction {I : Type*} [Fintype I] [DecidableEq I]
    {s t : I → V} {T : ℕ} (C : CausalIntegralCode G s t T)
    (h : ∀ e, C.direction e = false) : ∀ e, (edgeRelabelCode G σ C).direction e = false := h

def edgeRelabelIncidentEquiv (v : V) :
    IncidentPort (edgeRelabelGraph G σ) v ≃ IncidentPort G v where
  toFun p := ⟨(σ p.val.1,p.val.2),p.property⟩
  invFun p := ⟨(σ.symm p.val.1,p.val.2),by
    simpa only [edgeRelabelGraph,Equiv.apply_symm_apply] using p.property⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

theorem edgeRelabel_degree [Fintype E] [Fintype F] (v : V) :
    incidenceDegree (edgeRelabelGraph G σ) v = incidenceDegree G v :=
  Nat.card_congr (edgeRelabelIncidentEquiv G σ v)

theorem edgeRelabel_simple (h : NoParallelEdges G) : NoParallelEdges (edgeRelabelGraph G σ) := by
  intro e f hh
  exact σ.injective (h (σ e) (σ f) hh)

theorem edgeRelabel_connected (h : (G.deleted ∅).Connected) :
    ((edgeRelabelGraph G σ).deleted ∅).Connected := (edgeRelabelIso G σ).connected_iff.mpr h

theorem edgeRelabel_distance {I : Type*} (s t : I → V) (b : ℕ)
    (h : G.OwnPairDistanceAtLeast ∅ s t b) :
    (edgeRelabelGraph G σ).OwnPairDistanceAtLeast ∅ s t b := by
  intro i p
  have hh := h i (p.map (edgeRelabelIso G σ).toHom)
  exact hh.trans_eq (SimpleGraph.Walk.length_map (edgeRelabelIso G σ).toHom p)

#print axioms edgeRelabelCode
#print axioms edgeRelabel_degree
#print axioms edgeRelabel_distance

end LiLi.Generalizations.BGS
