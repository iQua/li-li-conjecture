import Generalizations.Code.IntegralCausalCode

/-!
# Full-duplex intermediate codes and a proved shared-capacity serialization

The input product multiplies full-duplex durations before applying a single
factor-two serialization. Requiring shared capacity at each intermediate step
would give the wrong recurrence. This separate type preserves the original
shared `CausalIntegralCode` interface and exposes that distinction explicitly.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily
open scoped BigOperators

structure CausalIntegralDuplexCode {V E I : Type*} [Fintype I] [DecidableEq I]
    (G : EdgeGraph V E) (source sink : I → V) (T : ℕ) where
  eventCount : ℕ
  time : Fin eventCount → Fin T
  edge : Fin eventCount → E
  direction : Fin eventCount → Bool
  sourceCoeff : Fin eventCount → IntegralForm.Row I
  predecessorCoeff : Fin eventCount → Fin eventCount → ℤ
  payloadRow : Fin eventCount → IntegralForm.Row I
  source_local : ∀ e i, sourceCoeff e i ≠ 0 →
    source i = G.endpoint (edge e) (direction e)
  predecessor_local : ∀ e p, predecessorCoeff e p ≠ 0 →
    G.endpoint (edge p) (!(direction p)) = G.endpoint (edge e) (direction e) ∧
      (time p).val < (time e).val
  payload_row_equation : ∀ e,
    payloadRow e = sourceCoeff e + ∑ p, predecessorCoeff e p • payloadRow p
  decoderSourceCoeff : I → IntegralForm.Row I
  decoderEventCoeff : I → Fin eventCount → ℤ
  decoder_source_local : ∀ i j, decoderSourceCoeff i j ≠ 0 → source j = sink i
  decoder_event_local : ∀ i e, decoderEventCoeff i e ≠ 0 →
    G.endpoint (edge e) (!(direction e)) = sink i
  exact_decoder_row : ∀ i,
    decoderSourceCoeff i + ∑ e, decoderEventCoeff i e • payloadRow e =
      IntegralForm.basis i
  fullDuplexBudget : Function.Injective (fun e => (time e, edge e, direction e))

namespace CausalIntegralDuplexCode

variable {V E I : Type*} [Fintype I] [DecidableEq I]
variable {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}

def ofShared (C : CausalIntegralCode G source sink T) :
    CausalIntegralDuplexCode G source sink T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payloadRow := C.payloadRow
  source_local := C.source_local
  predecessor_local := C.predecessor_local
  payload_row_equation := C.payload_row_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local := C.decoder_source_local
  decoder_event_local := C.decoder_event_local
  exact_decoder_row := C.exact_decoder_row
  fullDuplexBudget := by
    intro e p h
    apply C.shared
    exact congrArg (fun x => (x.1, x.2.1)) h

variable (C : CausalIntegralDuplexCode G source sink T)

def serializedTime (e : Fin C.eventCount) : Fin (2 * T) :=
  ⟨2 * (C.time e).val + if C.direction e then 1 else 0, by
    have ht := (C.time e).isLt
    split <;> omega⟩

theorem serialization_strict {e p : Fin C.eventCount}
    (h : (C.time p).val < (C.time e).val) :
    (C.serializedTime p).val < (C.serializedTime e).val := by
  simp only [serializedTime]
  split_ifs <;> omega

theorem serialization_shared :
    Function.Injective (fun e => (C.serializedTime e, C.edge e)) := by
  intro e p h
  have ht : (C.serializedTime e).val = (C.serializedTime p).val :=
    congrArg (fun x => x.1.val) h
  have he : C.edge e = C.edge p := congrArg Prod.snd h
  apply C.fullDuplexBudget
  simp only [serializedTime] at ht
  have heq : C.time e = C.time p := by
    apply Fin.ext
    split_ifs at ht <;> omega
  have hd : C.direction e = C.direction p := by
    cases hde : C.direction e <;> cases hdp : C.direction p <;>
      simp_all <;> omega
  simp [heq, he, hd]

def serialize : CausalIntegralCode G source sink (2 * T) where
  eventCount := C.eventCount
  time := C.serializedTime
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payloadRow := C.payloadRow
  source_local := C.source_local
  predecessor_local := by
    intro e p hp
    exact ⟨(C.predecessor_local e p hp).1,
      C.serialization_strict (C.predecessor_local e p hp).2⟩
  payload_row_equation := C.payload_row_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local := C.decoder_source_local
  decoder_event_local := C.decoder_event_local
  exact_decoder_row := C.exact_decoder_row
  shared := C.serialization_shared

@[simp] theorem serialize_payloadRow (e : Fin C.eventCount) :
    C.serialize.payloadRow e = C.payloadRow e := rfl

def padTime (T' : ℕ) (hT : T ≤ T') :
    CausalIntegralDuplexCode G source sink T' where
  eventCount := C.eventCount
  time e := Fin.castLE hT (C.time e)
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payloadRow := C.payloadRow
  source_local := C.source_local
  predecessor_local := C.predecessor_local
  payload_row_equation := C.payload_row_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local := C.decoder_source_local
  decoder_event_local := C.decoder_event_local
  exact_decoder_row := C.exact_decoder_row
  fullDuplexBudget := by
    intro e p h
    apply C.fullDuplexBudget
    have ht : C.time e = C.time p := Fin.ext (congrArg (fun z => z.1.val) h)
    have he : C.edge e = C.edge p := congrArg (fun z => z.2.1) h
    have hd : C.direction e = C.direction p := congrArg (fun z => z.2.2) h
    simp [ht, he, hd]

#print axioms serialization_shared
#print axioms serialize
#print axioms padTime

end CausalIntegralDuplexCode

end LiLi.Generalizations.Code
