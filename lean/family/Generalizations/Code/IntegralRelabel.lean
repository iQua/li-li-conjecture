import Generalizations.Code.IntegralDuplexCode

/-! Exact relabeling of integral codes without changing physical budgets. -/

namespace LiLi.Generalizations.Code.CausalIntegralDuplexCode

open LiLi.InputFamily
open scoped BigOperators

variable {V E I : Type*} [Fintype I] [DecidableEq I]
variable {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}

def withTerminals (C : CausalIntegralDuplexCode G source sink T)
    (source' sink' : I → V) (hs : ∀ i, source i = source' i) (ht : ∀ i, sink i = sink' i) :
    CausalIntegralDuplexCode G source' sink' T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payloadRow := C.payloadRow
  source_local e i h := (hs i).symm.trans (C.source_local e i h)
  predecessor_local := C.predecessor_local
  payload_row_equation := C.payload_row_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local i j h := (hs j).symm.trans ((C.decoder_source_local i j h).trans (ht i))
  decoder_event_local i e h := (C.decoder_event_local i e h).trans (ht i)
  exact_decoder_row := C.exact_decoder_row
  fullDuplexBudget := C.fullDuplexBudget

def mapVertices {W : Type*} (C : CausalIntegralDuplexCode G source sink T)
    (H : EdgeGraph W E) (host : V → W)
    (he : ∀ e b, H.endpoint e b = host (G.endpoint e b)) :
    CausalIntegralDuplexCode H (host ∘ source) (host ∘ sink) T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payloadRow := C.payloadRow
  source_local e i h := by
    simpa only [he, Function.comp_def] using congrArg host (C.source_local e i h)
  predecessor_local e p h := by
    exact ⟨by simpa only [he] using congrArg host (C.predecessor_local e p h).1,
      (C.predecessor_local e p h).2⟩
  payload_row_equation := C.payload_row_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local i j h := congrArg host (C.decoder_source_local i j h)
  decoder_event_local i e h := by
    simpa only [he, Function.comp_def] using congrArg host (C.decoder_event_local i e h)
  exact_decoder_row := C.exact_decoder_row
  fullDuplexBudget := C.fullDuplexBudget

def reindexSessions {J : Type*} [Fintype J] [DecidableEq J]
    (C : CausalIntegralDuplexCode G source sink T) (σ : J ≃ I) :
    CausalIntegralDuplexCode G (source ∘ σ) (sink ∘ σ) T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff e j := C.sourceCoeff e (σ j)
  predecessorCoeff := C.predecessorCoeff
  payloadRow e j := C.payloadRow e (σ j)
  source_local e j h := C.source_local e (σ j) h
  predecessor_local := C.predecessor_local
  payload_row_equation e := by
    funext j
    have h := congrArg (fun c => c (σ j)) (C.payload_row_equation e)
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply] using h
  decoderSourceCoeff i j := C.decoderSourceCoeff (σ i) (σ j)
  decoderEventCoeff i e := C.decoderEventCoeff (σ i) e
  decoder_source_local i j h := C.decoder_source_local (σ i) (σ j) h
  decoder_event_local i e h := C.decoder_event_local (σ i) e h
  exact_decoder_row i := by
    funext j
    have h := congrArg (fun c => c (σ j)) (C.exact_decoder_row (σ i))
    simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, IntegralForm.basis] using h
  fullDuplexBudget := C.fullDuplexBudget

#print axioms mapVertices
#print axioms reindexSessions

end LiLi.Generalizations.Code.CausalIntegralDuplexCode
