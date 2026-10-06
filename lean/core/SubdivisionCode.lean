import WireCode

/-!
Private two-edge subdivision with unit-start block pipelining. The number of
blocks is NOT time-dilated: only the fixed per-edge offsets are doubled.
-/
namespace LiLi.SubdivisionCode
open LiLi.WireNetwork LiLi.InputFamily
open scoped BigOperators

variable {N M : ℕ} (C : Circuit N M)
abbrev Input (B : ℕ) := WireCode.Input (N := N) B
abbrev Vertex := C.Vertex ⊕ C.Edge
abbrev Edge := C.Edge × Bool
abbrev RawEvent (B : ℕ) := Fin B × Edge C

noncomputable def graph : EdgeGraph (Vertex C) (Edge C) where
  endpoint e b := if b then PrivateSubdivision.subHead C.head e else PrivateSubdivision.subTail C.tail e
  loopless e := PrivateSubdivision.sub_loop_free C.tail C.head e

@[simp] theorem graph_first_tail (e : C.Edge) : (graph C).endpoint (e,false) false = Sum.inl (C.tail e) := rfl
@[simp] theorem graph_first_head (e : C.Edge) : (graph C).endpoint (e,false) true = Sum.inr e := rfl
@[simp] theorem graph_second_tail (e : C.Edge) : (graph C).endpoint (e,true) false = Sum.inr e := rfl
@[simp] theorem graph_second_head (e : C.Edge) : (graph C).endpoint (e,true) true = Sum.inl (C.head e) := rfl

theorem simple_incidence (a b : Edge C)
    (h : ((graph C).endpoint a false = (graph C).endpoint b false ∧
      (graph C).endpoint a true = (graph C).endpoint b true) ∨
      ((graph C).endpoint a false = (graph C).endpoint b true ∧
      (graph C).endpoint a true = (graph C).endpoint b false)) : a = b :=
  PrivateSubdivision.no_parallel_halves C.tail C.head C.loop_free a b h

noncomputable def eventAt (B : ℕ) : Fin (Fintype.card (RawEvent C B)) ≃ RawEvent C B :=
  (Fintype.equivFin _).symm
noncomputable def eventIndex (B : ℕ) (b : Fin B) (e : C.Edge) (half : Bool) :
    Fin (Fintype.card (RawEvent C B)) := (eventAt C B).symm (b,e,half)
@[simp] theorem eventAt_index (B : ℕ) (b : Fin B) (e : C.Edge) (h : Bool) :
    eventAt C B (eventIndex C B b e h) = (b,e,h) := Equiv.apply_symm_apply _ _

noncomputable def eventTime (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    Fin (B + 2*(M+1)) :=
  ⟨(eventAt C B p).1.val + 2*C.sendOffset (eventAt C B p).2.1 - 2 +
      if (eventAt C B p).2.2 then 1 else 0, by
    have hb := (eventAt C B p).1.isLt
    have ht := C.sendOffset_le (eventAt C B p).2.1
    have hp : 0 < C.sendOffset (eventAt C B p).2.1 := by unfold Circuit.sendOffset; omega
    split <;> omega⟩
noncomputable def eventEdge (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) : Edge C :=
  (eventAt C B p).2
noncomputable def eventPayload (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) : LinearForm (Input (N := N) B) :=
  (WireCode.wireLinear C (eventAt C B p).2.1).comp
    (WireCode.blockProjection (N := N) B (eventAt C B p).1)

@[simp] theorem edge_index (B : ℕ) (b : Fin B) (e : C.Edge) (h : Bool) :
    eventEdge C B (eventIndex C B b e h) = (e,h) := by simp [eventEdge]
@[simp] theorem time_index (B : ℕ) (b : Fin B) (e : C.Edge) (h : Bool) :
    (eventTime C B (eventIndex C B b e h)).val = b.val + 2*C.sendOffset e - 2 + if h then 1 else 0 := by
  simp [eventTime]
@[simp] theorem payload_index (B : ℕ) (X : Input (N := N) B → Bit) (b : Fin B) (e : C.Edge) (h : Bool) :
    eventPayload C B (eventIndex C B b e h) X = C.wireValue (fun r => X (b,r)) e := by
  simp only [eventPayload, eventAt_index, LinearMap.comp_apply, WireCode.wireLinear_apply]
  rfl

def source (B : ℕ) (i : Input (N := N) B) : Vertex C := Sum.inl (C.input i.2)
def sink (B : ℕ) (P : Equiv.Perm (Fin N)) (i : Input (N := N) B) : Vertex C := Sum.inl (C.output (P i.2))

noncomputable def Known (B : ℕ) (v : Vertex C) (t : ℕ) : Submodule Bit (LinearForm (Input (N := N) B)) :=
  localKnowledge (source C B) (fun p => (graph C).endpoint (eventEdge C B p) true)
    (fun p => (eventTime C B p).val) (eventPayload C B) v t

theorem shared_budget (B : ℕ) : Function.Injective (fun p => (eventTime C B p, eventEdge C B p)) := by
  intro p q h
  apply (eventAt C B).injective
  have he : (eventAt C B p).2 = (eventAt C B q).2 := by
    simpa only [eventEdge] using congrArg (fun z : Fin (B+2*(M+1)) × Edge C => z.2) h
  have ht := congrArg (fun z => z.1.val) h
  simp only [eventTime] at ht
  rw [he] at ht
  apply Prod.ext _ he
  apply Fin.ext
  have hp : 0 < C.sendOffset (eventAt C B q).2.1 := by unfold Circuit.sendOffset; omega
  split_ifs at ht <;> omega

theorem relay_time (B : ℕ) (b : Fin B) (e : C.Edge) :
    (eventTime C B (eventIndex C B b e false)).val < (eventTime C B (eventIndex C B b e true)).val := by
  simp [time_index]

theorem gate_time (B : ℕ) (b : Fin B) (e f : C.Edge) (h : C.head e = C.tail f) :
    (eventTime C B (eventIndex C B b e true)).val < (eventTime C B (eventIndex C B b f false)).val := by
  simp only [time_index, ↓reduceIte, add_zero]
  have hc := C.strict_local_causality e f h
  have hp : 0 < C.sendOffset e := by unfold Circuit.sendOffset; omega
  omega

theorem relay_payload (B : ℕ) (b : Fin B) (e : C.Edge) :
    eventPayload C B (eventIndex C B b e true) = eventPayload C B (eventIndex C B b e false) := by
  apply LinearMap.ext
  intro X
  simp only [payload_index]

theorem relay_known (B : ℕ) (b : Fin B) (e : C.Edge) :
    eventPayload C B (eventIndex C B b e true) ∈ Known C B (Sum.inr e)
      (eventTime C B (eventIndex C B b e true)).val := by
  rw [relay_payload]
  have h := localKnowledge_received (source C B)
    (fun p => (graph C).endpoint (eventEdge C B p) true) (fun p => (eventTime C B p).val)
    (eventPayload C B) (eventIndex C B b e false) (relay_time C B b e)
  simpa only [Known, edge_index, graph_first_head] using h

theorem received_known (B : ℕ) (b : Fin B) (e f : C.Edge) (h : C.head e = C.tail f) :
    eventPayload C B (eventIndex C B b e true) ∈ Known C B (Sum.inl (C.tail f))
      (eventTime C B (eventIndex C B b f false)).val := by
  have hh := localKnowledge_received (source C B)
    (fun p => (graph C).endpoint (eventEdge C B p) true) (fun p => (eventTime C B p).val)
    (eventPayload C B) (eventIndex C B b e true) (gate_time C B b e f h)
  simpa only [Known, edge_index, graph_second_head, h] using hh
theorem source_payload (B : ℕ) (b : Fin B) (r : Fin N) :
    eventPayload C B (eventIndex C B b ⟨r,⟨0,by omega⟩⟩ false) = LinearMap.proj (b,r) := by
  apply LinearMap.ext
  intro X
  rw [payload_index]
  exact C.source_value (fun r => X (b,r)) r

theorem source_known (B : ℕ) (b : Fin B) (r : Fin N) (t : ℕ) :
    eventPayload C B (eventIndex C B b ⟨r,⟨0,by omega⟩⟩ false) ∈ Known C B (Sum.inl (C.input r)) t := by
  rw [source_payload]
  exact localKnowledge_source (source C B) _ _ _ (b,r) t

theorem control_payload (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.control q) (C.control_mem_uses q)) false) =
      eventPayload C B (eventIndex C B b (C.incoming q (C.control q) (C.control_mem_uses q)) true) := by
  apply LinearMap.ext
  intro X
  simpa only [payload_index] using (C.gate_local_equations (fun r => X (b,r)) q).1

theorem target_payload (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.target q) (C.target_mem_uses q)) false) =
      eventPayload C B (eventIndex C B b (C.incoming q (C.target q) (C.target_mem_uses q)) true) +
      eventPayload C B (eventIndex C B b (C.incoming q (C.control q) (C.control_mem_uses q)) true) := by
  apply LinearMap.ext
  intro X
  simpa only [payload_index, LinearMap.add_apply] using
    (C.gate_local_equations (fun r => X (b,r)) q).2

theorem control_known (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.control q) (C.control_mem_uses q)) false) ∈
      Known C B (Sum.inl (C.tail (C.outgoing q (C.control q) (C.control_mem_uses q))))
        (eventTime C B (eventIndex C B b (C.outgoing q (C.control q) (C.control_mem_uses q)) false)).val := by
  rw [control_payload]
  exact received_known C B b _ _ (by simp)

theorem target_known (B : ℕ) (b : Fin B) (q : Fin M) :
    eventPayload C B (eventIndex C B b (C.outgoing q (C.target q) (C.target_mem_uses q)) false) ∈
      Known C B (Sum.inl (C.tail (C.outgoing q (C.target q) (C.target_mem_uses q))))
        (eventTime C B (eventIndex C B b (C.outgoing q (C.target q) (C.target_mem_uses q)) false)).val := by
  rw [target_payload]
  apply Submodule.add_mem
  · exact received_known C B b _ _ (by simp)
  · exact received_known C B b _ _ (by simp)

theorem outgoing_congr (q : Fin M) (r s : Fin N)
    (hr : q ∈ C.uses r) (hs : q ∈ C.uses s) (h : r = s) :
    C.outgoing q r hr = C.outgoing q s hs := by subst s; rfl

/-- Every compiled wire transmission is locally available strictly before it is sent. -/
theorem first_known (B : ℕ) (b : Fin B) (e : C.Edge) :
    eventPayload C B (eventIndex C B b e false) ∈
      Known C B (Sum.inl (C.tail e)) (eventTime C B (eventIndex C B b e false)).val := by
  rcases e with ⟨r,i⟩
  by_cases hz : i.val = 0
  · have hi : i = ⟨0,by omega⟩ := Fin.ext hz
    rw [hi]
    simpa [Circuit.tail] using source_known C B b r ((eventTime C B (eventIndex C B b ⟨r,⟨0,by omega⟩⟩ false)).val)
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


theorem send_known_raw (B : ℕ) (b : Fin B) (e : C.Edge) (h : Bool) :
    eventPayload C B (eventIndex C B b e h) ∈
      Known C B ((graph C).endpoint (e,h) false) (eventTime C B (eventIndex C B b e h)).val := by
  cases h
  · exact first_known C B b e
  · exact relay_known C B b e

theorem send_known (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    eventPayload C B p ∈ Known C B ((graph C).endpoint (eventEdge C B p) false) (eventTime C B p).val := by
  have hp : eventIndex C B (eventAt C B p).1 (eventAt C B p).2.1 (eventAt C B p).2.2 = p :=
    (eventAt C B).symm_apply_apply p
  simpa only [hp, eventEdge] using
    send_known_raw C B (eventAt C B p).1 (eventAt C B p).2.1 (eventAt C B p).2.2

theorem decoded_payload (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (b : Fin B) (r : Fin N) :
    eventPayload C B (eventIndex C B b ⟨P r,⟨(C.uses (P r)).card,by omega⟩⟩ true) = LinearMap.proj (b,r) := by
  apply LinearMap.ext
  intro X
  rw [payload_index, C.sink_value]
  exact hP (fun r => X (b,r)) r

theorem decode_known (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (i : Input (N := N) B) : LinearMap.proj i ∈ Known C B (sink C B P i) (B+2*(M+1)) := by
  let e : C.Edge := ⟨P i.2,⟨(C.uses (P i.2)).card,by omega⟩⟩
  have h := localKnowledge_received (source C B)
    (fun p => (graph C).endpoint (eventEdge C B p) true) (fun p => (eventTime C B p).val)
    (eventPayload C B) (eventIndex C B i.1 e true) (eventTime C B (eventIndex C B i.1 e true)).isLt
  rw [show eventPayload C B (eventIndex C B i.1 e true) = LinearMap.proj i by
    exact decoded_payload C B P hP i.1 i.2] at h
  have hend : C.head e = C.output (P i.2) := by simp [e, Circuit.head]
  rw [edge_index, graph_second_head, hend] at h
  simpa only [Known, sink] using h

/-- Exact code on the private simple subdivision, preserving unit block-start rate. -/
noncomputable def finiteBlockCode (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    CausalBinaryCode (graph C) (source C B) (sink C B P) (B+2*(M+1)) :=
  CausalBinaryCode.ofLocalKnowledge (graph C) (source C B) (sink C B P)
    (B+2*(M+1)) (Fintype.card (RawEvent C B)) (eventTime C B) (eventEdge C B)
    (fun _ => false) (eventPayload C B)
    (by
      intro p q h
      apply shared_budget C B
      exact Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h))
    (by intro p; simpa [Known] using send_known C B p)
    (by intro i; simpa [Known] using decode_known C B P hP i)

theorem finiteBlockCode_shared (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    (finiteBlockCode C B P hP).SharedCapacity := shared_budget C B

/-- The N macro-session pairs stay distinct after subdivision. -/
theorem terminals_injective (P : Equiv.Perm (Fin N)) : Function.Injective
    (fun p : Fin N × Bool => if p.2 then (Sum.inl (C.output (P p.1)) : Vertex C)
      else Sum.inl (C.input p.1)) := by
  rintro ⟨r,b⟩ ⟨s,d⟩ h
  cases b <;> cases d
  · have he : r = s := C.input_injective (Sum.inl.inj h)
    simp [he]
  · exact (C.input_ne_output r (P s) (Sum.inl.inj h)).elim
  · exact (C.input_ne_output s (P r) (Sum.inl.inj h.symm)).elim
  · have he : P r = P s := C.output_injective (Sum.inl.inj h)
    simp [P.injective he]

noncomputable def blockProtocol (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    WireCode.BlockProtocol (graph C) N B (B+2*(M+1)) where
  sessionSource r := Sum.inl (C.input r)
  sessionSink r := Sum.inl (C.output (P r))
  terminals_injective := terminals_injective C P
  code := finiteBlockCode C B P hP
  shared := finiteBlockCode_shared C B P hP

@[simp] theorem blockProtocol_rate (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r) :
    (blockProtocol C B P hP).rate = (B : ℚ) / (B+2*(M+1)) := by simp [WireCode.BlockProtocol.rate]

#print axioms simple_incidence
#print axioms finiteBlockCode
#print axioms blockProtocol

end LiLi.SubdivisionCode
