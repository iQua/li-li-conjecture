import ThroughputOne
import V2.Relaxed174Witness
import V2.Strict574Witness

/-! Extensional model of arbitrary deterministic binary fixed-schedule
codes. A payload is an arbitrary Boolean function determined by the
sender's inputs and strictly earlier receipts. The demanded bit is
determined by the sink's local view. Every deterministic fixed-schedule
protocol in the manuscript satisfies these conditions. The cut bound
does not assume linearity, and the lower bound uses actual linear codes. -/
namespace V2.Completion
open LiLi.InputFamily
open scoped BigOperators

structure LocalBinaryCode {V E I : Type*} (G : EdgeGraph V E)
    (source sink : I → V) (T : Nat) where
  eventCount : Nat
  time : Fin eventCount → Fin T
  edge : Fin eventCount → E
  direction : Fin eventCount → Bool
  payload : Fin eventCount → (I → Bit) → Bit
  payload_local : ∀ e x y,
    (∀ i, source i = G.endpoint (edge e) (direction e) → x i = y i) →
    (∀ p, G.endpoint (edge p) (!(direction p)) = G.endpoint (edge e) (direction e) →
      (time p).val < (time e).val → payload p x = payload p y) →
    payload e x = payload e y
  decoder_local : ∀ i x y,
    (∀ j, source j = sink i → x j = y j) →
    (∀ e, G.endpoint (edge e) (!(direction e)) = sink i → payload e x = payload e y) →
    x i = y i
  shared : Function.Injective (fun e => (time e, edge e))

namespace LocalBinaryCode
section Linear
variable {V E I : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T : Nat}

def ofLinear (C : CausalBinaryCode G source sink T) (hs : C.SharedCapacity) :
    LocalBinaryCode G source sink T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  payload := fun e x => C.payload e x
  payload_local := by
    intro e x y hsrc hprior
    rw [C.payload_equation e x, C.payload_equation e y]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      by_cases h : C.sourceCoeff e i = 0
      · simp [h]
      · rw [hsrc i (C.source_local e i h)]
    · apply Finset.sum_congr rfl
      intro p hp
      by_cases h : C.predecessorCoeff e p = 0
      · simp [h]
      · have hl := C.predecessor_local e p h
        rw [hprior p hl.1 hl.2]
  decoder_local := by
    intro i x y hsrc hrecv
    calc
      x i = (∑ j, C.decoderSourceCoeff i j * x j) +
          ∑ e, C.decoderEventCoeff i e * C.payload e x := (C.exact_decoder i x).symm
      _ = (∑ j, C.decoderSourceCoeff i j * y j) +
          ∑ e, C.decoderEventCoeff i e * C.payload e y := by
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          by_cases h : C.decoderSourceCoeff i j = 0
          · simp [h]
          · rw [hsrc j (C.decoder_source_local i j h)]
        · apply Finset.sum_congr rfl
          intro e he
          by_cases h : C.decoderEventCoeff i e = 0
          · simp [h]
          · rw [hrecv e (C.decoder_event_local i e h)]
      _ = y i := C.exact_decoder i y
  shared := hs

end Linear

section Cut
variable {V E I : Type*} {G : EdgeGraph V E} {source sink : I → V} {T : Nat}
  (C : LocalBinaryCode G source sink T) (v : V)

theorem outsidePayloadEqual (x y : I → Bit)
    (outside : ∀ i, source i ≠ v → x i = y i)
    (outward : ∀ e, G.endpoint (C.edge e) (C.direction e) = v →
      C.payload e x = C.payload e y) :
    ∀ e, G.endpoint (C.edge e) (C.direction e) ≠ v → C.payload e x = C.payload e y := by
  have main : ∀ n, ∀ e, (C.time e).val = n →
      G.endpoint (C.edge e) (C.direction e) ≠ v → C.payload e x = C.payload e y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he hout
      apply C.payload_local e x y
      · intro i hs
        exact outside i (by rw [hs]; exact hout)
      · intro p hp ht
        by_cases hv : G.endpoint (C.edge p) (C.direction p) = v
        · exact outward p hv
        · exact ih (C.time p).val (by omega) p rfl hv
  intro e he
  exact main (C.time e).val e rfl he

theorem outsideDecoderEqual (x y : I → Bit)
    (outside : ∀ i, source i ≠ v → x i = y i)
    (outward : ∀ e, G.endpoint (C.edge e) (C.direction e) = v →
      C.payload e x = C.payload e y)
    (i : I) (hi : sink i ≠ v) : x i = y i := by
  apply C.decoder_local i x y
  · intro j hj
    exact outside j (by rw [hj]; exact hi)
  · intro e he
    by_cases hv : G.endpoint (C.edge e) (C.direction e) = v
    · exact outward e hv
    · exact outsidePayloadEqual C v x y outside outward e hv

end Cut

section Packing
variable {V E I : Type*} {G : EdgeGraph V E} {source sink : I → V} {T d : Nat}
  (C : LocalBinaryCode G source sink T) (cut : Fin d → E)

noncomputable def cutTranscript (x : I → Bit) (s : Fin d × Fin T) : Bit := by
  classical
  exact if h : ∃ e, C.edge e = cut s.1 ∧ C.time e = s.2
    then C.payload h.choose x else 0

theorem cutTranscript_event (x : I → Bit) (p : Fin d) (e : Fin C.eventCount)
    (he : C.edge e = cut p) :
    cutTranscript C cut x (p,C.time e) = C.payload e x := by
  classical
  have hh : ∃ q, C.edge q = cut p ∧ C.time q = C.time e := ⟨e,he,rfl⟩
  rw [cutTranscript, dif_pos hh]
  have hq : hh.choose = e :=
    C.shared (Prod.ext hh.choose_spec.2 (hh.choose_spec.1.trans he.symm))
  rw [hq]

end Packing

section Selection
variable {I J : Type*} (select : J ↪ I)

noncomputable def selectedInput (X : J → Bit) (i : I) : Bit := by
  classical
  exact if h : ∃ j, select j = i then X h.choose else 0

@[simp] theorem selectedInput_selected (X : J → Bit) (j : J) :
    selectedInput select X (select j) = X j := by
  classical
  have h : ∃ p, select p = select j := ⟨j,rfl⟩
  rw [selectedInput, dif_pos h]
  rw [select.injective h.choose_spec]

theorem selectedInput_outside {V : Type*} {source : I → V} (v : V)
    (at_site : ∀ j, source (select j) = v)
    (X Y : J → Bit) (i : I) (hi : source i ≠ v) :
    selectedInput select X i = selectedInput select Y i := by
  classical
  have h : ¬∃ j, select j = i := by
    rintro ⟨j,hj⟩
    exact hi (hj ▸ at_site j)
  simp [selectedInput,h]

end Selection

/-- A singleton cut with d incident cables conveys at most d*T independent
bits originating there and decoded outside. No linearity is assumed. -/
theorem singletonCutBound {V E I J : Type*} [Fintype J]
    {G : EdgeGraph V E} {source sink : I → V} {T d : Nat}
    (C : LocalBinaryCode G source sink T) (v : V) (cut : Fin d → E)
    (covers : ∀ e b, G.endpoint e b = v → ∃ p, cut p = e)
    (select : J ↪ I) (at_site : ∀ j, source (select j) = v)
    (away : ∀ j, sink (select j) ≠ v) :
    Fintype.card J ≤ d * T := by
  classical
  have inj : Function.Injective
      (fun X : J → Bit => cutTranscript C cut (selectedInput select X)) := by
    intro X Y h
    have hout : ∀ e, G.endpoint (C.edge e) (C.direction e) = v →
        C.payload e (selectedInput select X) = C.payload e (selectedInput select Y) := by
      intro e he
      obtain ⟨p,hp⟩ := covers (C.edge e) (C.direction e) he
      have eq := congrFun h (p,C.time e)
      change cutTranscript C cut (selectedInput select X) (p,C.time e) =
        cutTranscript C cut (selectedInput select Y) (p,C.time e) at eq
      rw [cutTranscript_event C cut (selectedInput select X) p e hp.symm,
        cutTranscript_event C cut (selectedInput select Y) p e hp.symm] at eq
      exact eq
    funext j
    have eq := outsideDecoderEqual C v (selectedInput select X) (selectedInput select Y)
      (selectedInput_outside select v at_site X Y) hout (select j) (away j)
    simpa only [selectedInput_selected] using eq
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end LocalBinaryCode

section Rates
variable {V E : Type*} (G : EdgeGraph V E) {K : Nat} (source sink : Fin K → V)

def deterministicRates : Set ℝ := {r | ∃ B T : Nat, 0 < T ∧
  Nonempty (LocalBinaryCode G (fun i : Fin B × Fin K => source i.2)
    (fun i : Fin B × Fin K => sink i.2) T) ∧ r = (B : ℝ) / T}

/-- Exact supremum for arbitrary deterministic and binary-linear codes. -/
theorem capacityOne (delay : Nat) (hdelay : 0 < delay)
    (upper : ∀ B T : Nat, LocalBinaryCode G
      (fun i : Fin B × Fin K => source i.2)
      (fun i : Fin B × Fin K => sink i.2) T → B ≤ T)
    (codes : ∀ B : Nat, ∃ C : CausalBinaryCode G
      (fun i : Fin B × Fin K => source i.2)
      (fun i : Fin B × Fin K => sink i.2) (B+delay), C.SharedCapacity) :
    IsLUB (deterministicRates G source sink) 1 ∧
      IsLUB (LiLi.ThroughputOne.achievableRates G source sink) 1 := by
  have upperRate : ∀ B T : Nat, B ≤ T → (B : ℝ) / T ≤ 1 := by
    intro B T h
    by_cases ht : T = 0
    · simp [ht]
    · apply (div_le_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero ht)).2
      exact_mod_cast h
  constructor
  · constructor
    · intro r hr
      obtain ⟨B,T,_,⟨C⟩,rfl⟩ := hr
      exact upperRate B T (upper B T C)
    · intro u hu
      by_contra hn
      obtain ⟨B,hB⟩ := LiLi.ThroughputOne.finite_rates_cofinal delay (lt_of_not_ge hn)
      obtain ⟨C,hs⟩ := codes B
      have hm : (B : ℝ) / (B + delay) ∈ deterministicRates G source sink := by
        refine ⟨B,B+delay,by omega,⟨LocalBinaryCode.ofLinear C hs⟩,?_⟩
        simp
      exact (not_lt_of_ge (hu hm)) hB
  · constructor
    · intro r hr
      obtain ⟨B,T,C,hs,rfl⟩ := hr
      exact upperRate B T (upper B T (LocalBinaryCode.ofLinear C hs))
    · intro u hu
      by_contra hn
      obtain ⟨B,hB⟩ := LiLi.ThroughputOne.finite_rates_cofinal delay (lt_of_not_ge hn)
      obtain ⟨C,hs⟩ := codes B
      have hm : (B : ℝ) / (B + delay) ∈ LiLi.ThroughputOne.achievableRates G source sink := by
        refine ⟨B,B+delay,C,hs,?_⟩
        simp
      exact (not_lt_of_ge (hu hm)) hB

end Rates

#print axioms LocalBinaryCode.singletonCutBound
#print axioms capacityOne
end V2.Completion

namespace V2.Relaxed174
open LiLi.InputFamily
open V2.Completion
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def cutCable (p : Fin 5) : Cable := Fin.ofNat 389 (#[0,1,2,9,16][p.val]!)
private def cutLabel (p : Fin 5) : Name := Fin.ofNat 42 (#[0,1,2,3,38][p.val]!)
private theorem cutLabelInjective : Function.Injective cutLabel := by native_decide
private theorem cutCovers : ∀ e : Cable, ∀ b : Bool, physicalGraph.endpoint e b = (0 : Vertex) →
    ∃ p : Fin 5, cutCable p = e := by native_decide
private theorem cutSources : ∀ p : Fin 5, sourceSite (cutLabel p) = (0 : Vertex) := by native_decide
private theorem cutSinks : ∀ p : Fin 5, sinkSite (cutLabel p) ≠ (0 : Vertex) := by native_decide

private def selectedFrames (B : Nat) : (Fin B × Fin 5) ↪ (Fin B × Name) :=
  (Function.Embedding.refl (Fin B)).prodMap ⟨cutLabel, cutLabelInjective⟩

theorem anyDeterministicBlockBound (B T : Nat)
    (C : LocalBinaryCode physicalGraph
      (fun i : Fin B × Name => sourceSite i.2)
      (fun i : Fin B × Name => sinkSite i.2) T) : B ≤ T := by
  have h := LocalBinaryCode.singletonCutBound C (0 : Vertex) cutCable cutCovers
    (selectedFrames B) (fun p => cutSources p.2) (fun p => cutSinks p.2)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem exactCodingCapacity :
    IsLUB (deterministicRates physicalGraph sourceSite sinkSite) 1 ∧
      IsLUB (LiLi.ThroughputOne.achievableRates physicalGraph sourceSite sinkSite) 1 := by
  apply capacityOne physicalGraph sourceSite sinkSite 22 (by decide) anyDeterministicBlockBound
  intro B
  exact ⟨blockCode B, block_shared B⟩

#print axioms anyDeterministicBlockBound
#print axioms exactCodingCapacity
end V2.Relaxed174

namespace V2.Strict574
open LiLi.InputFamily
open V2.Completion
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def cutCable (p : Fin 1) : Cable := Fin.ofNat 777 (#[0][p.val]!)
private def cutLabel (p : Fin 1) : Name := Fin.ofNat 42 (#[0][p.val]!)
private theorem cutLabelInjective : Function.Injective cutLabel := by native_decide
private theorem cutCovers : ∀ e : Cable, ∀ b : Bool, physicalGraph.endpoint e b = (0 : Vertex) →
    ∃ p : Fin 1, cutCable p = e := by native_decide
private theorem cutSources : ∀ p : Fin 1, sourceSite (cutLabel p) = (0 : Vertex) := by native_decide
private theorem cutSinks : ∀ p : Fin 1, sinkSite (cutLabel p) ≠ (0 : Vertex) := by native_decide

private def selectedFrames (B : Nat) : (Fin B × Fin 1) ↪ (Fin B × Name) :=
  (Function.Embedding.refl (Fin B)).prodMap ⟨cutLabel, cutLabelInjective⟩

theorem anyDeterministicBlockBound (B T : Nat)
    (C : LocalBinaryCode physicalGraph
      (fun i : Fin B × Name => sourceSite i.2)
      (fun i : Fin B × Name => sinkSite i.2) T) : B ≤ T := by
  have h := LocalBinaryCode.singletonCutBound C (0 : Vertex) cutCable cutCovers
    (selectedFrames B) (fun p => cutSources p.2) (fun p => cutSinks p.2)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem exactCodingCapacity :
    IsLUB (deterministicRates physicalGraph sourceSite sinkSite) 1 ∧
      IsLUB (LiLi.ThroughputOne.achievableRates physicalGraph sourceSite sinkSite) 1 := by
  apply capacityOne physicalGraph sourceSite sinkSite 36 (by decide) anyDeterministicBlockBound
  intro B
  exact ⟨V2.Frames.shiftedCode scalarCode B scalar_edge_injective,
    V2.Frames.shifted_shared scalarCode B scalar_edge_injective⟩

#print axioms anyDeterministicBlockBound
#print axioms exactCodingCapacity
end V2.Strict574
