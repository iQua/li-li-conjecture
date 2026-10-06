import WireNetwork
import InputFamily

/-!
Actual finite causal binary protocol for the explicit undirected wire graph.
One micro-input is used for each (block,register); every one is arbitrary and
recovered at its permuted leaf. Multiple block inputs at one source vertex
represent the ordinary finite block message of that unicast session.
-/
namespace LiLi.WireCode
open LiLi.WireNetwork LiLi.InputFamily
open scoped BigOperators

variable {N M : ℕ} (C : Circuit N M)

noncomputable def stepLinear (q : Fin M) : (Fin N → Bit) →ₗ[Bit] (Fin N → Bit) :=
  LinearMap.pi fun r => if r = C.target q then
    (LinearMap.proj r : LinearForm (Fin N)) + LinearMap.proj (C.control q) else LinearMap.proj r

theorem stepLinear_apply (q : Fin M) (x : Fin N → Bit) :
    stepLinear C q x = C.step q x := by
  funext r
  by_cases h : r = C.target q <;>
    simp [stepLinear, Circuit.step, Function.update_apply, h]

noncomputable def stateLinear (C : Circuit N M) : ℕ →
    ((Fin N → Bit) →ₗ[Bit] (Fin N → Bit))
  | 0 => LinearMap.id
  | n+1 => if h : n < M then (stepLinear C ⟨n,h⟩).comp (stateLinear C n)
    else stateLinear C n

theorem stateLinear_apply (n : ℕ) (x : Fin N → Bit) :
    stateLinear C n x = C.state x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stateLinear, Circuit.state]
    split_ifs <;> simp [stepLinear_apply, ih]

noncomputable def wireLinear (e : C.Edge) : LinearForm (Fin N) :=
  (LinearMap.proj e.1).comp (stateLinear C (C.startStep e))

@[simp] theorem wireLinear_apply (e : C.Edge) (x : Fin N → Bit) :
    wireLinear C e x = C.wireValue x e := by simp [wireLinear, stateLinear_apply, Circuit.wireValue]

noncomputable def graph : EdgeGraph C.Vertex C.Edge where
  endpoint e b := if b then C.head e else C.tail e
  loopless e := C.loop_free e

@[simp] theorem graph_tail (e : C.Edge) : (graph C).endpoint e false = C.tail e := rfl
@[simp] theorem graph_head (e : C.Edge) : (graph C).endpoint e true = C.head e := rfl

abbrev Input (B : ℕ) := Fin B × Fin N
abbrev RawEvent (B : ℕ) := Fin B × C.Edge

noncomputable def eventAt (B : ℕ) : Fin (Fintype.card (RawEvent C B)) ≃ RawEvent C B :=
  (Fintype.equivFin _).symm

noncomputable def eventIndex (B : ℕ) (b : Fin B) (e : C.Edge) :
    Fin (Fintype.card (RawEvent C B)) := (eventAt C B).symm (b,e)

@[simp] theorem eventAt_index (B : ℕ) (b : Fin B) (e : C.Edge) :
    eventAt C B (eventIndex C B b e) = (b,e) := Equiv.apply_symm_apply _ _

noncomputable def eventTime (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) : Fin (B+M) :=
  ⟨(eventAt C B p).1.val + C.sendOffset (eventAt C B p).2 - 1, by
    have hb := (eventAt C B p).1.isLt
    have ht := C.sendOffset_le (eventAt C B p).2
    have hp : 0 < C.sendOffset (eventAt C B p).2 := by unfold Circuit.sendOffset; omega
    omega⟩

noncomputable def blockProjection (B : ℕ) (b : Fin B) :
    (Input (N := N) B → Bit) →ₗ[Bit] (Fin N → Bit) :=
  LinearMap.pi fun r => LinearMap.proj (b,r)

noncomputable def eventPayload (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    LinearForm (Input (N := N) B) :=
  (wireLinear C (eventAt C B p).2).comp (blockProjection (N := N) B (eventAt C B p).1)

@[simp] theorem payload_index (B : ℕ) (X : Input (N := N) B → Bit) (b : Fin B) (e : C.Edge) :
    eventPayload C B (eventIndex C B b e) X = C.wireValue (fun r => X (b,r)) e := by
  simp only [eventPayload, eventAt_index, LinearMap.comp_apply, wireLinear_apply]
  rfl

@[simp] theorem time_index (B : ℕ) (b : Fin B) (e : C.Edge) :
    (eventTime C B (eventIndex C B b e)).val = b.val + C.sendOffset e - 1 := by
  simp [eventTime]

def source (B : ℕ) (i : Input (N := N) B) : C.Vertex := C.input i.2

def sink (B : ℕ) (P : Equiv.Perm (Fin N)) (i : Input (N := N) B) : C.Vertex := C.output (P i.2)

noncomputable def eventEdge (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) : C.Edge :=
  (eventAt C B p).2

@[simp] theorem edge_index (B : ℕ) (b : Fin B) (e : C.Edge) :
    eventEdge C B (eventIndex C B b e) = e := by simp [eventEdge]

theorem shared_budget (B : ℕ) :
    Function.Injective (fun p => (eventTime C B p, eventEdge C B p)) := by
  intro p q h
  apply (eventAt C B).injective
  have he : (eventAt C B p).2 = (eventAt C B q).2 := by
    simpa only [eventEdge] using congrArg (fun z : Fin (B+M) × C.Edge => z.2) h
  have ht := congrArg (fun x => x.1.val) h
  simp only [eventTime] at ht
  apply Prod.ext _ he
  apply Fin.ext
  rw [he] at ht
  have hp : 0 < C.sendOffset (eventAt C B q).2 := by unfold Circuit.sendOffset; omega
  omega

theorem event_time_causal (B : ℕ) (b : Fin B) (e f : C.Edge)
    (h : C.head e = C.tail f) :
    (eventTime C B (eventIndex C B b e)).val < (eventTime C B (eventIndex C B b f)).val := by
  rw [time_index, time_index]
  have hc := C.strict_local_causality e f h
  have hp : 0 < C.sendOffset e := by unfold Circuit.sendOffset; omega
  omega

noncomputable def Known (B : ℕ) (v : C.Vertex) (t : ℕ) :
    Submodule Bit (LinearForm (Input (N := N) B)) :=
  localKnowledge (source C B) (fun p => C.head (eventEdge C B p))
    (fun p => (eventTime C B p).val) (eventPayload C B) v t

theorem source_payload (B : ℕ) (b : Fin B) (r : Fin N) :
    eventPayload C B (eventIndex C B b ⟨r,⟨0,by omega⟩⟩) = LinearMap.proj (b,r) := by
  apply LinearMap.ext
  intro X
  rw [payload_index]
  exact C.source_value (fun r => X (b,r)) r

theorem source_known (B : ℕ) (b : Fin B) (r : Fin N) (t : ℕ) :
    eventPayload C B (eventIndex C B b ⟨r,⟨0,by omega⟩⟩) ∈ Known C B (C.input r) t := by
  rw [source_payload]
  exact localKnowledge_source (source C B) _ _ _ (b,r) t

theorem received_known (B : ℕ) (b : Fin B) (e f : C.Edge)
    (h : C.head e = C.tail f) :
    eventPayload C B (eventIndex C B b e) ∈
      Known C B (C.tail f) (eventTime C B (eventIndex C B b f)).val := by
  have hh := localKnowledge_received (source C B)
    (fun p => C.head (eventEdge C B p)) (fun p => (eventTime C B p).val)
    (eventPayload C B) (eventIndex C B b e) (event_time_causal C B b e f h)
  simpa only [Known, edge_index, h] using hh

theorem control_payload (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.control q) (C.control_mem_uses q))) =
      eventPayload C B (eventIndex C B b (C.incoming q (C.control q) (C.control_mem_uses q))) := by
  apply LinearMap.ext
  intro X
  simpa only [payload_index] using (C.gate_local_equations (fun r => X (b,r)) q).1

theorem target_payload (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.target q) (C.target_mem_uses q))) =
      eventPayload C B (eventIndex C B b (C.incoming q (C.target q) (C.target_mem_uses q))) +
      eventPayload C B (eventIndex C B b (C.incoming q (C.control q) (C.control_mem_uses q))) := by
  apply LinearMap.ext
  intro X
  simpa only [payload_index, LinearMap.add_apply] using
    (C.gate_local_equations (fun r => X (b,r)) q).2

theorem control_known (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.control q) (C.control_mem_uses q))) ∈
      Known C B (C.tail (C.outgoing q (C.control q) (C.control_mem_uses q)))
        (eventTime C B (eventIndex C B b (C.outgoing q (C.control q) (C.control_mem_uses q)))).val := by
  rw [control_payload]
  exact received_known C B b _ _ (by simp)

theorem target_known (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.target q) (C.target_mem_uses q))) ∈
      Known C B (C.tail (C.outgoing q (C.target q) (C.target_mem_uses q)))
        (eventTime C B (eventIndex C B b (C.outgoing q (C.target q) (C.target_mem_uses q)))).val := by
  rw [target_payload]
  apply Submodule.add_mem
  · exact received_known C B b _ _ (by simp)
  · exact received_known C B b _ _ (by simp)

theorem outgoing_congr (q : Fin M) (r s : Fin N)
    (hr : q ∈ C.uses r) (hs : q ∈ C.uses s) (h : r = s) :
    C.outgoing q r hr = C.outgoing q s hs := by subst s; rfl

/-- Every compiled wire transmission is locally available strictly before it is sent. -/
theorem send_known_raw (B : ℕ) (b : Fin B) (e : C.Edge) :
    eventPayload C B (eventIndex C B b e) ∈
      Known C B (C.tail e) (eventTime C B (eventIndex C B b e)).val := by
  rcases e with ⟨r,i⟩
  by_cases hz : i.val = 0
  · have hi : i = ⟨0,by omega⟩ := Fin.ext hz
    rw [hi]
    simpa [Circuit.tail] using source_known C B b r ((eventTime C B (eventIndex C B b ⟨r,⟨0,by omega⟩⟩)).val)
  · let q : Fin M := C.occurrence r ⟨i.val-1,by omega⟩
    have ht : C.tail ⟨r,i⟩ = C.gate q := by simp [Circuit.tail, hz, q]
    have hu : q ∈ C.uses r := C.occurrence_mem r _
    have he := C.outgoing_unique ⟨r,i⟩ q ht hu
    have htouch := C.occurrence_touches r ⟨i.val-1,by omega⟩
    change C.control q = r ∨ C.target q = r at htouch
    rcases htouch with hc | ht'
    · have he' : (⟨r,i⟩ : C.Edge) = C.outgoing q (C.control q) (C.control_mem_uses q) := by
        exact he.trans (outgoing_congr C q r (C.control q) hu (C.control_mem_uses q) hc.symm)
      rw [he']
      exact control_known C B b q
    · have he' : (⟨r,i⟩ : C.Edge) = C.outgoing q (C.target q) (C.target_mem_uses q) := by
        exact he.trans (outgoing_congr C q r (C.target q) hu (C.target_mem_uses q) ht'.symm)
      rw [he']
      exact target_known C B b q

theorem send_known (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    eventPayload C B p ∈ Known C B (C.tail (eventEdge C B p)) (eventTime C B p).val := by
  have hp : eventIndex C B (eventAt C B p).1 (eventAt C B p).2 = p := by
    exact (eventAt C B).symm_apply_apply p
  simpa only [hp, eventEdge] using
    send_known_raw C B (eventAt C B p).1 (eventAt C B p).2

theorem decoded_payload (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (b : Fin B) (r : Fin N) :
    eventPayload C B (eventIndex C B b ⟨P r,⟨(C.uses (P r)).card,by omega⟩⟩) =
      LinearMap.proj (b,r) := by
  apply LinearMap.ext
  intro X
  rw [payload_index, C.sink_value]
  exact hP (fun r => X (b,r)) r

theorem decode_known (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (i : Input (N := N) B) : LinearMap.proj i ∈ Known C B (sink C B P i) (B+M) := by
  let e : C.Edge := ⟨P i.2,⟨(C.uses (P i.2)).card,by omega⟩⟩
  have h := localKnowledge_received (source C B)
    (fun p => C.head (eventEdge C B p)) (fun p => (eventTime C B p).val)
    (eventPayload C B) (eventIndex C B i.1 e) (eventTime C B (eventIndex C B i.1 e)).isLt
  rw [show eventPayload C B (eventIndex C B i.1 e) = LinearMap.proj i by
    exact decoded_payload C B P hP i.1 i.2] at h
  have hend : C.head e = C.output (P i.2) := by simp [e, Circuit.head]
  rw [edge_index, hend] at h
  simpa only [Known, sink] using h

/-- A real finite causal binary code in the same model used for the input family.
Its N sessions each carry B independent bits, represented as B micro-inputs
at the same source leaf and same corresponding output leaf. -/
noncomputable def finiteBlockCode (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    CausalBinaryCode (graph C) (source C B) (sink C B P) (B+M) :=
  CausalBinaryCode.ofLocalKnowledge (graph C) (source C B) (sink C B P)
    (B+M) (Fintype.card (RawEvent C B)) (eventTime C B) (eventEdge C B)
    (fun _ => false) (eventPayload C B)
    (by
      intro p q h
      apply shared_budget C B
      exact Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h))
    (by
      intro p
      simpa [Known, graph] using send_known C B p)
    (by
      intro i
      simpa [Known, graph] using decode_known C B P hP i)

/-- Both directions share the capacity-one wire budget. -/
theorem finiteBlockCode_shared (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    (finiteBlockCode C B P hP).SharedCapacity := by
  exact shared_budget C B

#print axioms finiteBlockCode
#print axioms finiteBlockCode_shared

/-- A distinct output leaf has no free initial source information. Its decoder
uses received event payloads only, as forced by the original locality rule. -/
theorem decoder_no_free_source (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (i j : Input (N := N) B) :
    (finiteBlockCode C B P hP).decoderSourceCoeff i j = 0 := by
  by_contra h
  have he := (finiteBlockCode C B P hP).decoder_source_local i j h
  exact C.input_ne_output j.2 (P i.2) he

/-- N sessions, each with an independent length-B binary message. -/
abbrev SessionMessages (B : ℕ) := Fin N → Fin B → Bit

/-- Reindexing the independent bits is a bijection; it does not create N*B
terminal pairs in the routing instance. -/
def groupBits (B : ℕ) : SessionMessages (N := N) B ≃ (Input (N := N) B → Bit) where
  toFun X i := X i.2 i.1
  invFun X r b := X (b,r)
  left_inv X := by funext r b; rfl
  right_inv X := by funext i; cases i; rfl

/-- Decode all B bits of one original session using the finite code's actual
local decoder coefficients. -/
noncomputable def decodedSession (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (X : SessionMessages (N := N) B) (r : Fin N) (b : Fin B) : Bit :=
  let D := finiteBlockCode C B P hP
  (∑ j, D.decoderSourceCoeff (b,r) j * groupBits (N := N) B X j) +
    ∑ e, D.decoderEventCoeff (b,r) e * D.payload e (groupBits (N := N) B X)

theorem decodedSession_correct (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (X : SessionMessages (N := N) B) (r : Fin N) :
    decodedSession C B P hP X r = X r := by
  funext b
  exact (finiteBlockCode C B P hP).exact_decoder (b,r) (groupBits (N := N) B X)

/-- A block protocol keeps session indices separate from bit/event indices. -/
structure BlockProtocol {V E : Type*} (G : EdgeGraph V E) (K B duration : ℕ) where
  sessionSource : Fin K → V
  sessionSink : Fin K → V
  terminals_injective : Function.Injective
    (fun p : Fin K × Bool => if p.2 then sessionSink p.1 else sessionSource p.1)
  code : CausalBinaryCode G (fun i : Fin B × Fin K => sessionSource i.2)
    (fun i : Fin B × Fin K => sessionSink i.2) duration
  shared : code.SharedCapacity

/-- Common per-session rate: B bits per duration, with K sessions unchanged. -/
def BlockProtocol.rate {V E K B duration} {G : EdgeGraph V E}
    (_ : BlockProtocol G K B duration) : ℚ := (B : ℚ) / duration

theorem terminals_injective (P : Equiv.Perm (Fin N)) :
    Function.Injective (fun p : Fin N × Bool => if p.2 then C.output (P p.1) else C.input p.1) := by
  rintro ⟨r,b⟩ ⟨s,d⟩ h
  cases b <;> cases d
  · have he : r = s := C.input_injective h
    simp [he]
  · exact (C.input_ne_output r (P s) h).elim
  · exact (C.input_ne_output s (P r) h.symm).elim
  · have he : P r = P s := C.output_injective h
    simp [P.injective he]

/-- Concrete N-session block protocol, with all 2N terminal leaves distinct. -/
noncomputable def blockProtocol (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    BlockProtocol (graph C) N B (B+M) where
  sessionSource := C.input
  sessionSink := fun r => C.output (P r)
  terminals_injective := terminals_injective C P
  code := finiteBlockCode C B P hP
  shared := finiteBlockCode_shared C B P hP

@[simp] theorem blockProtocol_rate (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    (blockProtocol C B P hP).rate = (B : ℚ) / (B+M) := by simp [BlockProtocol.rate]

#print axioms blockProtocol
#print axioms decodedSession_correct

end LiLi.WireCode

