import Generalizations.Code.IntegralCausalCode
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integer local knowledge and causal reification

All coefficient extraction takes place in a module over the integers.  No
field inverse or alphabet-dependent basis choice is used.  Known input rows
may be correlated functions of the ultimate independent source tuple.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily
open scoped BigOperators

namespace IntegralForm

theorem row_eq_sum_basis {I : Type*} [Fintype I] [DecidableEq I] (c : Row I) :
    c = ∑ i, c i • basis i := by
  ext j
  simp [basis,Finset.sum_apply]

end IntegralForm

namespace IntegralKnowledge

noncomputable def availableRow {V I Ev : Type*} [DecidableEq I]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → IntegralForm.Row I) (v : V) (t : ℕ) :
    I ⊕ Ev → IntegralForm.Row I := by
  classical
  exact fun z => match z with
    | Sum.inl i => (if source i = v then (1 : ℤ) else 0) • IntegralForm.basis i
    | Sum.inr e => (if time e < t ∧ receiver e = v then (1 : ℤ) else 0) • payload e

def known {V I Ev : Type*} [DecidableEq I]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → IntegralForm.Row I) (v : V) (t : ℕ) :
    Submodule ℤ (IntegralForm.Row I) :=
  Submodule.span ℤ (Set.range (availableRow source receiver time payload v t))

theorem coefficients {V I Ev : Type*} [Fintype I] [DecidableEq I] [Fintype Ev]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → IntegralForm.Row I) (v : V) (t : ℕ) (f : IntegralForm.Row I)
    (hf : f ∈ known source receiver time payload v t) :
    ∃ s : IntegralForm.Row I, ∃ p : Ev → ℤ,
      (∀ i, s i ≠ 0 → source i = v) ∧
      (∀ e, p e ≠ 0 → time e < t ∧ receiver e = v) ∧
      f = s + ∑ e, p e • payload e := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hf
  let s : IntegralForm.Row I := fun i => c (Sum.inl i) * (if source i = v then 1 else 0)
  let p : Ev → ℤ := fun e => c (Sum.inr e) * (if time e < t ∧ receiver e = v then 1 else 0)
  refine ⟨s,p,?_,?_,?_⟩
  · intro i hi
    by_contra h
    exact hi (by simp [s,h])
  · intro e he
    by_contra h
    exact he (by simp [p,h])
  · have heq : (∑ i, s i • IntegralForm.basis i) + ∑ e, p e • payload e = f := by
      simpa [availableRow,Fintype.sum_sum_type,smul_smul,s,p] using hc
    rw [← IntegralForm.row_eq_sum_basis s] at heq
    exact heq.symm

theorem source_known {V I Ev : Type*} [DecidableEq I]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → IntegralForm.Row I) (i : I) (t : ℕ) :
    IntegralForm.basis i ∈ known source receiver time payload (source i) t := by
  classical
  apply Submodule.subset_span
  refine ⟨Sum.inl i,?_⟩
  simp [availableRow]

theorem received_known {V I Ev : Type*} [DecidableEq I]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → IntegralForm.Row I) (e : Ev) {t : ℕ} (ht : time e < t) :
    payload e ∈ known source receiver time payload (receiver e) t := by
  classical
  apply Submodule.subset_span
  refine ⟨Sum.inr e,?_⟩
  simp [availableRow,ht]

theorem mono {V I Ev : Type*} [DecidableEq I]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → IntegralForm.Row I) (v : V) {t t' : ℕ} (ht : t ≤ t') :
    known source receiver time payload v t ≤ known source receiver time payload v t' := by
  classical
  apply Submodule.span_le.mpr
  rintro f ⟨i | e,rfl⟩
  · by_cases h : source i = v
    · simpa [availableRow,h] using source_known source receiver time payload i t'
    · simp [availableRow,h]
  · by_cases h : time e < t ∧ receiver e = v
    · simpa [availableRow,h] using
        received_known source receiver time payload e (h.1.trans_le ht)
    · simp [availableRow,h]

end IntegralKnowledge

noncomputable def CausalIntegralCode.ofLocalKnowledge {V E I : Type*}
    [Fintype I] [DecidableEq I]
    (G : EdgeGraph V E) (source sink : I → V) (T n : ℕ)
    (time : Fin n → Fin T) (edge : Fin n → E) (direction : Fin n → Bool)
    (payload : Fin n → IntegralForm.Row I)
    (budget : Function.Injective (fun e => (time e,edge e)))
    (sendKnown : ∀ e, payload e ∈ IntegralKnowledge.known source
      (fun p => G.endpoint (edge p) (!(direction p))) (fun p => (time p).val)
      payload (G.endpoint (edge e) (direction e)) (time e).val)
    (decodeKnown : ∀ i, IntegralForm.basis i ∈ IntegralKnowledge.known source
      (fun p => G.endpoint (edge p) (!(direction p))) (fun p => (time p).val)
      payload (sink i) T) : CausalIntegralCode G source sink T := by
  classical
  let hs e := IntegralKnowledge.coefficients source
    (fun p => G.endpoint (edge p) (!(direction p))) (fun p => (time p).val) payload
    (G.endpoint (edge e) (direction e)) (time e).val (payload e) (sendKnown e)
  let hd i := IntegralKnowledge.coefficients source
    (fun p => G.endpoint (edge p) (!(direction p))) (fun p => (time p).val) payload
    (sink i) T (IntegralForm.basis i) (decodeKnown i)
  choose sc pc hsc hpc heq using hs
  choose dsc dpc hdsc hdpc hdeq using hd
  exact {
    eventCount := n, time := time, edge := edge, direction := direction
    sourceCoeff := sc, predecessorCoeff := pc, payloadRow := payload
    source_local := hsc
    predecessor_local := fun e p hp => ⟨(hpc e p hp).2,(hpc e p hp).1⟩
    payload_row_equation := heq
    decoderSourceCoeff := dsc, decoderEventCoeff := dpc
    decoder_source_local := hdsc
    decoder_event_local := fun i e he => (hdpc i e he).2
    exact_decoder_row := fun i => (hdeq i).symm
    shared := budget }

namespace CausalIntegralCode

variable {V E I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalIntegralCode G source sink T)

theorem substituted_payload_mem (P : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row J)
    (K : Submodule ℤ (IntegralForm.Row J)) (e : Fin C.eventCount)
    (hs : ∀ i, C.sourceCoeff e i ≠ 0 → P (IntegralForm.basis i) ∈ K)
    (hp : ∀ p, C.predecessorCoeff e p ≠ 0 → P (C.payloadRow p) ∈ K) :
    P (C.payloadRow e) ∈ K := by
  have heq : P (C.payloadRow e) =
      (∑ i, C.sourceCoeff e i • P (IntegralForm.basis i)) +
      ∑ p, C.predecessorCoeff e p • P (C.payloadRow p) := by
    have hsrow : P (C.sourceCoeff e) = ∑ i, C.sourceCoeff e i • P (IntegralForm.basis i) := by
      calc
        P (C.sourceCoeff e) = P (∑ i, C.sourceCoeff e i • IntegralForm.basis i) :=
          congrArg P (IntegralForm.row_eq_sum_basis (C.sourceCoeff e))
        _ = _ := by simp only [map_sum,map_smul]
    have hh := congrArg P (C.payload_row_equation e)
    simp only [map_add,map_sum,map_smul] at hh
    rw [hsrow] at hh
    exact hh
  rw [heq]
  apply K.add_mem
  · apply K.sum_mem
    intro i _
    by_cases h : C.sourceCoeff e i = 0
    · simp [h]
    · exact K.smul_mem _ (hs i h)
  · apply K.sum_mem
    intro p _
    by_cases h : C.predecessorCoeff e p = 0
    · simp [h]
    · exact K.smul_mem _ (hp p h)

theorem substituted_decoder_mem (P : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row J)
    (K : Submodule ℤ (IntegralForm.Row J)) (i : I)
    (hs : ∀ j, C.decoderSourceCoeff i j ≠ 0 → P (IntegralForm.basis j) ∈ K)
    (hp : ∀ e, C.decoderEventCoeff i e ≠ 0 → P (C.payloadRow e) ∈ K) :
    P (IntegralForm.basis i) ∈ K := by
  have heq : P (IntegralForm.basis i) =
      (∑ j, C.decoderSourceCoeff i j • P (IntegralForm.basis j)) +
      ∑ e, C.decoderEventCoeff i e • P (C.payloadRow e) := by
    have hsrow : P (C.decoderSourceCoeff i) =
        ∑ j, C.decoderSourceCoeff i j • P (IntegralForm.basis j) := by
      calc
        P (C.decoderSourceCoeff i) =
            P (∑ j, C.decoderSourceCoeff i j • IntegralForm.basis j) :=
          congrArg P (IntegralForm.row_eq_sum_basis (C.decoderSourceCoeff i))
        _ = _ := by simp only [map_sum,map_smul]
    have hh := congrArg P (C.exact_decoder_row i)
    simp only [map_add,map_sum,map_smul] at hh
    rw [hsrow] at hh
    exact hh.symm
  rw [heq]
  apply K.add_mem
  · apply K.sum_mem
    intro j _
    by_cases h : C.decoderSourceCoeff i j = 0
    · simp [h]
    · exact K.smul_mem _ (hs j h)
  · apply K.sum_mem
    intro e _
    by_cases h : C.decoderEventCoeff i e = 0
    · simp [h]
    · exact K.smul_mem _ (hp e h)

/-- Concrete placed-subroutine correctness over integer rows, including
strict time and receiver checks.  No independence of intermediate rows is
assumed; the output is locally available at the actual completion time. -/
theorem placed_subroutine_correct {W Ev : Type*}
    (globalSource : J → W) (globalReceiver : Ev → W)
    (globalTime : Ev → ℕ) (globalPayload : Ev → IntegralForm.Row J)
    (host : V → W) (offset : ℕ) (place : Fin C.eventCount → Ev)
    (P : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row J)
    (time_eq : ∀ e, globalTime (place e) = offset + (C.time e).val)
    (receiver_eq : ∀ e, globalReceiver (place e) =
      host (G.endpoint (C.edge e) (!(C.direction e))))
    (payload_eq : ∀ e, globalPayload (place e) = P (C.payloadRow e))
    (inputKnown : ∀ i, P (IntegralForm.basis i) ∈
      IntegralKnowledge.known globalSource globalReceiver globalTime globalPayload
        (host (source i)) offset) :
    (∀ e, P (C.payloadRow e) ∈
      IntegralKnowledge.known globalSource globalReceiver globalTime globalPayload
        (host (G.endpoint (C.edge e) (C.direction e))) (offset + (C.time e).val)) ∧
    (∀ i, P (IntegralForm.basis i) ∈
      IntegralKnowledge.known globalSource globalReceiver globalTime globalPayload
        (host (sink i)) (offset + T)) := by
  constructor
  · intro e
    apply C.substituted_payload_mem P
    · intro i hi
      have hh := inputKnown i
      rw [C.source_local e i hi] at hh
      exact IntegralKnowledge.mono _ _ _ _ _ (by omega) hh
    · intro p hp
      obtain ⟨hloc,ht⟩ := C.predecessor_local e p hp
      have hh := IntegralKnowledge.received_known globalSource globalReceiver globalTime globalPayload
        (place p) (t := offset + (C.time e).val) (by rw [time_eq]; omega)
      simpa [payload_eq,receiver_eq,hloc] using hh
  · intro i
    apply C.substituted_decoder_mem P
    · intro j hj
      have hh := inputKnown j
      rw [C.decoder_source_local i j hj] at hh
      exact IntegralKnowledge.mono _ _ _ _ _ (by omega) hh
    · intro e he
      have ht := (C.time e).isLt
      have hh := IntegralKnowledge.received_known globalSource globalReceiver globalTime globalPayload
        (place e) (t := offset + T) (by rw [time_eq]; omega)
      simpa [payload_eq,receiver_eq,C.decoder_event_local i e he] using hh

end CausalIntegralCode

#print axioms IntegralKnowledge.coefficients
#print axioms CausalIntegralCode.ofLocalKnowledge
#print axioms CausalIntegralCode.placed_subroutine_correct

end LiLi.Generalizations.Code
