import Generalizations.Code.IntegralCircuit
import Generalizations.Code.IntegralLocalKnowledge
import Generalizations.Code.IntegralBlockProtocol
import Generalizations.Graph.SplitDegree

/-!
# An actual shared-capacity integral code on the split graph

The source bank contains every register, including workspace. The compiler's
eventual signed-permutation identity is an explicit decoder-row argument here;
it is not asserted by the graph or by this pipeline construction.
-/

namespace LiLi.Generalizations.Code.SplitPipeline

set_option maxHeartbeats 800000

open LiLi.WireNetwork LiLi.InputFamily
open LiLi.Generalizations.Graph

variable {N M : ℕ} (C : Circuit N M) (coefficient : Fin M → ℤ)

abbrev Input (B : ℕ) := Fin B × Fin N
abbrev RawEvent (B : ℕ) := Fin B × Split.Edge C

noncomputable def blockMap (B : ℕ) (b : Fin B) :
    IntegralForm.Row (Fin N) →ₗ[ℤ] IntegralForm.Row (Input (N := N) B) :=
  LinearMap.pi fun i => if i.1 = b then LinearMap.proj i.2 else 0

@[simp] theorem blockMap_basis (B : ℕ) (b : Fin B) (r : Fin N) :
    blockMap (N := N) B b (IntegralForm.basis r) = IntegralForm.basis (b, r) := by
  ext ⟨b', r'⟩
  by_cases hb : b' = b
  · subst b'
    simp [blockMap, IntegralForm.basis]
  · simp [blockMap, IntegralForm.basis, hb]

noncomputable def offset : Split.Edge C → ℕ
  | Sum.inl e => 2 * C.time (C.tail e)
  | Sum.inr q => 2 * q.val + 1

theorem offset_le (e : Split.Edge C) : offset C e ≤ 2 * M := by
  cases e with
  | inl e =>
    have h := C.sendOffset_le e
    simp only [Circuit.sendOffset] at h
    simp only [offset]
    omega
  | inr q =>
    have h := q.isLt
    simp only [offset]
    omega

noncomputable def rawPayload (B : ℕ) (b : Fin B) :
    Split.Edge C → IntegralForm.Row (Input (N := N) B)
  | Sum.inl e => blockMap B b (IntegralCircuit.wireRow C coefficient e)
  | Sum.inr q => blockMap B b (IntegralCircuit.controlRow C coefficient q)

noncomputable def eventAt (B : ℕ) :
    Fin (Fintype.card (RawEvent C B)) ≃ RawEvent C B := (Fintype.equivFin _).symm

noncomputable def eventIndex (B : ℕ) (b : Fin B) (e : Split.Edge C) :
    Fin (Fintype.card (RawEvent C B)) := (eventAt C B).symm (b, e)

@[simp] theorem eventAt_index (B : ℕ) (b : Fin B) (e : Split.Edge C) :
    eventAt C B (eventIndex C B b e) = (b, e) := Equiv.apply_symm_apply _ _

noncomputable def eventTime (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    Fin (B + 2 * M) :=
  ⟨(eventAt C B p).1.val + offset C (eventAt C B p).2, by
    have hb := (eventAt C B p).1.isLt
    have ho := offset_le C (eventAt C B p).2
    omega⟩

noncomputable def eventEdge (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    Split.Edge C := (eventAt C B p).2

noncomputable def payload (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    IntegralForm.Row (Input (N := N) B) :=
  rawPayload C coefficient B (eventAt C B p).1 (eventAt C B p).2

def source (B : ℕ) (i : Input (N := N) B) : Split.Vertex C := Split.input C i.2
def sink (B : ℕ) (P : Equiv.Perm (Fin N)) (i : Input (N := N) B) : Split.Vertex C :=
  Split.output C (P i.2)

noncomputable def receiver (B : ℕ) (p : Fin (Fintype.card (RawEvent C B))) :
    Split.Vertex C := Split.head C (eventEdge C B p)

noncomputable def known (B : ℕ) (v : Split.Vertex C) (t : ℕ) :
    Submodule ℤ (IntegralForm.Row (Input (N := N) B)) :=
  IntegralKnowledge.known (source C B) (receiver C B)
    (fun e => (eventTime C B e).val) (payload C coefficient B) v t

theorem raw_known_after (B : ℕ) (b : Fin B) (e : Split.Edge C) (t : ℕ)
    (ht : b.val + offset C e < t) :
    rawPayload C coefficient B b e ∈ known C coefficient B (Split.head C e) t := by
  have h := IntegralKnowledge.received_known (source C B) (receiver C B)
    (fun e => (eventTime C B e).val) (payload C coefficient B) (eventIndex C B b e)
    (by simpa [eventTime] using ht)
  simpa [known, payload, receiver, eventEdge] using h

theorem incoming_offset (q : Fin M) (r : Fin N) (hu : q ∈ C.uses r) :
    offset C (Sum.inl (C.incoming q r hu)) < 2 * q.val + 1 := by
  have h := C.temporal_edge (C.incoming q r hu)
  rw [C.head_incoming] at h
  simp only [Circuit.time_gate] at h
  simp only [offset]
  omega

@[simp] theorem outgoing_offset (q : Fin M) (r : Fin N) (hu : q ∈ C.uses r) :
    offset C (Sum.inl (C.outgoing q r hu)) = 2 * q.val + 2 := by
  simp [offset, C.tail_outgoing, Circuit.time_gate]
  omega

@[simp] theorem head_incoming_control (q : Fin M) :
    Split.head C (Sum.inl (C.incoming q (C.control q) (C.control_mem_uses q))) =
      Split.gate C q false := by
  change Split.liftEndpoint C (C.control q)
    (C.head (C.incoming q (C.control q) (C.control_mem_uses q))) = _
  rw [C.head_incoming]
  simp [Split.liftEndpoint, Split.port, Circuit.gate]

@[simp] theorem head_incoming_target (q : Fin M) :
    Split.head C (Sum.inl (C.incoming q (C.target q) (C.target_mem_uses q))) =
      Split.gate C q true := by
  change Split.liftEndpoint C (C.target q)
    (C.head (C.incoming q (C.target q) (C.target_mem_uses q))) = _
  rw [C.head_incoming]
  simp [Split.liftEndpoint, Split.port, (C.distinct q).symm, Circuit.gate]

@[simp] theorem tail_outgoing_control (q : Fin M) :
    Split.tail C (Sum.inl (C.outgoing q (C.control q) (C.control_mem_uses q))) =
      Split.gate C q false := by
  change Split.liftEndpoint C (C.control q)
    (C.tail (C.outgoing q (C.control q) (C.control_mem_uses q))) = _
  rw [C.tail_outgoing]
  simp [Split.liftEndpoint, Split.port, Circuit.gate]

@[simp] theorem tail_outgoing_target (q : Fin M) :
    Split.tail C (Sum.inl (C.outgoing q (C.target q) (C.target_mem_uses q))) =
      Split.gate C q true := by
  change Split.liftEndpoint C (C.target q)
    (C.tail (C.outgoing q (C.target q) (C.target_mem_uses q))) = _
  rw [C.tail_outgoing]
  simp [Split.liftEndpoint, Split.port, (C.distinct q).symm, Circuit.gate]

theorem internal_known (B : ℕ) (b : Fin B) (q : Fin M) :
    rawPayload C coefficient B b (Sum.inr q) ∈
      known C coefficient B (Split.tail C (Sum.inr q))
        (b.val + offset C (Sum.inr q)) := by
  have ht := incoming_offset C q (C.control q) (C.control_mem_uses q)
  have h := raw_known_after C coefficient B b
    (Sum.inl (C.incoming q (C.control q) (C.control_mem_uses q)))
    (b.val + 2 * q.val + 1) (by omega)
  simpa [rawPayload, IntegralCircuit.incoming_control_row, Split.tail, offset,
    Nat.add_assoc] using h

theorem control_out_known (B : ℕ) (b : Fin B) (q : Fin M) :
    rawPayload C coefficient B b
        (Sum.inl (C.outgoing q (C.control q) (C.control_mem_uses q))) ∈
      known C coefficient B (Split.gate C q false) (b.val + 2 * q.val + 2) := by
  have ht := incoming_offset C q (C.control q) (C.control_mem_uses q)
  have h := raw_known_after C coefficient B b
    (Sum.inl (C.incoming q (C.control q) (C.control_mem_uses q)))
    (b.val + 2 * q.val + 2) (by omega)
  simpa [rawPayload, IntegralCircuit.incoming_control_row,
    IntegralCircuit.outgoing_control_row] using h

theorem target_out_known (B : ℕ) (b : Fin B) (q : Fin M) :
    rawPayload C coefficient B b
        (Sum.inl (C.outgoing q (C.target q) (C.target_mem_uses q))) ∈
      known C coefficient B (Split.gate C q true) (b.val + 2 * q.val + 2) := by
  have ht := incoming_offset C q (C.target q) (C.target_mem_uses q)
  have hy := raw_known_after C coefficient B b
    (Sum.inl (C.incoming q (C.target q) (C.target_mem_uses q)))
    (b.val + 2 * q.val + 2) (by omega)
  have hx := raw_known_after C coefficient B b (Sum.inr q)
    (b.val + 2 * q.val + 2) (by simp [offset]; omega)
  simp only [head_incoming_target] at hy
  change rawPayload C coefficient B b (Sum.inr q) ∈
    known C coefficient B (Split.gate C q true) (b.val + 2 * q.val + 2) at hx
  have h := (known C coefficient B (Split.gate C q true)
    (b.val + 2 * q.val + 2)).add_mem hy
      ((known C coefficient B (Split.gate C q true)
        (b.val + 2 * q.val + 2)).smul_mem (coefficient q) hx)
  simpa only [rawPayload, IntegralCircuit.outgoing_target_row, map_add, map_smul] using h

theorem first_known (B : ℕ) (b : Fin B) (r : Fin N) :
    rawPayload C coefficient B b (Sum.inl (Split.firstWire C r)) ∈
      known C coefficient B (Split.input C r) b.val := by
  have h := IntegralKnowledge.source_known (source C B) (receiver C B)
    (fun e => (eventTime C B e).val) (payload C coefficient B) (b, r) b.val
  have hr : IntegralCircuit.wireRow C coefficient (Split.firstWire C r) =
      IntegralForm.basis r := IntegralCircuit.source_value C coefficient IntegralForm.basis r
  simpa only [known, source, rawPayload, hr, blockMap_basis] using h

theorem send_known_raw (B : ℕ) (b : Fin B) (e : Split.Edge C) :
    rawPayload C coefficient B b e ∈
      known C coefficient B (Split.tail C e) (b.val + offset C e) := by
  cases e with
  | inr q => exact internal_known C coefficient B b q
  | inl e =>
    cases ht : C.tail e with
    | inl q =>
      have htouch := C.tail_gate_touches e q ht
      rcases htouch with hc | htar
      · have hu : q ∈ C.uses e.1 := by rw [← hc]; exact C.control_mem_uses q
        have he := C.outgoing_unique e q ht hu
        have he' : e = C.outgoing q (C.control q) (C.control_mem_uses q) := by
          simpa only [← hc] using he
        subst e
        simpa [Nat.add_assoc] using control_out_known C coefficient B b q
      · have hu : q ∈ C.uses e.1 := by rw [← htar]; exact C.target_mem_uses q
        have he := C.outgoing_unique e q ht hu
        have he' : e = C.outgoing q (C.target q) (C.target_mem_uses q) := by
          simpa only [← htar] using he
        subst e
        simpa [Nat.add_assoc] using target_out_known C coefficient B b q
    | inr p =>
      rcases p with ⟨r, side⟩
      cases side with
      | false =>
        have hsplit : Split.wireTail C e = Split.input C r := by
          simp [Split.wireTail, ht, Split.liftEndpoint, Split.input]
        have he := Split.wireTail_eq_input_unique C e r hsplit
        subst e
        simpa [offset, Split.firstWire, Circuit.tail, Circuit.time_input,
          Split.tail, Split.wireTail, Split.liftEndpoint, Split.input, Circuit.input, Circuit.time] using
          first_known C coefficient B b r
      | true => exact (C.tail_ne_output e r ht).elim

theorem shared_budget (B : ℕ) :
    Function.Injective (fun e => (eventTime C B e, eventEdge C B e)) := by
  intro e p h
  have he := congrArg (fun z : Fin (B + 2 * M) × Split.Edge C => z.2) h
  change (eventAt C B e).2 = (eventAt C B p).2 at he
  have ht : (eventTime C B e).val = (eventTime C B p).val :=
    congrArg (fun z => z.1.val) h
  simp only [eventTime] at ht
  rw [he] at ht
  have hb : (eventAt C B e).1 = (eventAt C B p).1 := by
    apply Fin.ext
    omega
  exact (eventAt C B).injective (Prod.ext hb he)

theorem decode_known (B : ℕ) (P : Equiv.Perm (Fin N)) (decoder : Fin N → ℤ)
    (hdecode : ∀ r, decoder r • IntegralCircuit.state C coefficient
      IntegralForm.basis M (P r) = IntegralForm.basis r) (i : Input (N := N) B) :
    IntegralForm.basis i ∈ known C coefficient B (sink C B P i) (B + 2 * M) := by
  rcases i with ⟨b, r⟩
  have ht := offset_le C (Sum.inl (Split.lastWire C (P r)))
  have hb := b.isLt
  have hk := raw_known_after C coefficient B b
    (Sum.inl (Split.lastWire C (P r))) (B + 2 * M) (by omega)
  have hhead : Split.head C (Sum.inl (Split.lastWire C (P r))) = Split.output C (P r) := by
    simp [Split.head, Split.wireHead, Split.lastWire, Circuit.head,
      Split.liftEndpoint, Circuit.output, Split.output]
  rw [hhead] at hk
  have hr : IntegralCircuit.wireRow C coefficient (Split.lastWire C (P r)) =
      IntegralCircuit.state C coefficient IntegralForm.basis M (P r) :=
    IntegralCircuit.sink_value C coefficient IntegralForm.basis (P r)
  have hd : decoder r • rawPayload C coefficient B b
      (Sum.inl (Split.lastWire C (P r))) = IntegralForm.basis (b, r) := by
    have h := congrArg (blockMap (N := N) B b) (hdecode r)
    simpa only [rawPayload, hr, map_smul, blockMap_basis] using h
  have h := (known C coefficient B (Split.output C (P r)) (B + 2 * M)).smul_mem
    (decoder r) hk
  rw [hd] at h
  exact h

/-- A finite, exact, local integral code on the actual split graph. -/
noncomputable def finiteCode (B : ℕ) (P : Equiv.Perm (Fin N)) (decoder : Fin N → ℤ)
    (hdecode : ∀ r, decoder r • IntegralCircuit.state C coefficient
      IntegralForm.basis M (P r) = IntegralForm.basis r) :
    CausalIntegralCode (Split.graph C) (source C B) (sink C B P) (B + 2 * M) := by
  apply CausalIntegralCode.ofLocalKnowledge (Split.graph C) (source C B) (sink C B P)
    (B + 2 * M) (Fintype.card (RawEvent C B)) (eventTime C B) (eventEdge C B)
    (fun _ => false) (payload C coefficient B) (shared_budget C B)
  · intro e
    exact send_known_raw C coefficient B (eventAt C B e).1 (eventAt C B e).2
  · intro i
    exact decode_known C coefficient B P decoder hdecode i

noncomputable def blockProtocol (B : ℕ) (hB : 0 < B) (hN : 0 < N)
    (P : Equiv.Perm (Fin N)) (decoder : Fin N → ℤ)
    (hdecode : ∀ r, decoder r • IntegralCircuit.state C coefficient
      IntegralForm.basis M (P r) = IntegralForm.basis r) :
    IntegralBlockProtocol (Split.graph C) N B (B + 2 * M) where
  sessions_pos := hN
  bits_pos := hB
  duration_pos := by omega
  sessionSource := Split.input C
  sessionSink := fun r => Split.output C (P r)
  terminals_injective := by
    intro a b h
    rcases a with ⟨a, u⟩
    rcases b with ⟨b, v⟩
    cases u <;> cases v <;> simp_all [Split.input, Split.output]
  code := finiteCode C coefficient B P decoder hdecode

@[simp] theorem blockProtocol_rate (B : ℕ) (hB : 0 < B) (hN : 0 < N)
    (P : Equiv.Perm (Fin N)) (decoder : Fin N → ℤ)
    (hdecode : ∀ r, decoder r • IntegralCircuit.state C coefficient
      IntegralForm.basis M (P r) = IntegralForm.basis r) :
    (blockProtocol C coefficient B hB hN P decoder hdecode).rate =
      (B : ℚ) / ((B + 2 * M : ℕ) : ℚ) := rfl

theorem scalar_edge_bijective (P : Equiv.Perm (Fin N)) (decoder : Fin N → ℤ)
    (hdecode : ∀ r, decoder r • IntegralCircuit.state C coefficient
      IntegralForm.basis M (P r) = IntegralForm.basis r) :
    Function.Bijective (finiteCode C coefficient 1 P decoder hdecode).edge := by
  constructor
  · intro e p h
    apply (eventAt C 1).injective
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact h
  · intro e
    refine ⟨eventIndex C 1 0 e, ?_⟩
    change eventEdge C 1 (eventIndex C 1 0 e) = e
    simp [eventEdge]

theorem directions_false (B : ℕ) (P : Equiv.Perm (Fin N)) (decoder : Fin N → ℤ)
    (hdecode : ∀ r, decoder r • IntegralCircuit.state C coefficient
      IntegralForm.basis M (P r) = IntegralForm.basis r)
    (e : Fin (finiteCode C coefficient B P decoder hdecode).eventCount) :
    (finiteCode C coefficient B P decoder hdecode).direction e = false := rfl

#print axioms send_known_raw
#print axioms shared_budget
#print axioms finiteCode
#print axioms scalar_edge_bijective

end LiLi.Generalizations.Code.SplitPipeline
