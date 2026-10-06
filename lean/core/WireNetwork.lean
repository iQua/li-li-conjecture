import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.SimpRw
import Lean.Elab.Tactic.Omega

/-!
# Concrete circuit wire graphs and fixed-offset communication

This file concerns Li--Li, Allerton 2004, §3.2.  Edges below have individual
identities; forgetting their chosen orientation does not identify parallel
edges.  Every register has its own distinct input and output vertex.

The finite code-to-CNOT compilation and the entire high-girth input family are
not assumed by a definition of network validity.  Statements conditional on
a circuit computing a permutation are explicitly named as such.
-/

namespace LiLi.WireNetwork

open scoped BigOperators

/-- A chronological list of elementary, two-distinct-register additions. -/
structure Circuit (N M : ℕ) where
  control : Fin M → Fin N
  target : Fin M → Fin N
  distinct : ∀ q, control q ≠ target q

namespace Circuit

variable {N M : ℕ} (C : Circuit N M)

/-- Gate occurrences on one register, with chronological order inherited from `Fin M`. -/
def uses (r : Fin N) : Finset (Fin M) :=
  Finset.univ.filter fun q => C.control q = r ∨ C.target q = r

/-- The increasing enumeration is constructed from the circuit, not supplied as an axiom. -/
noncomputable def occurrence (r : Fin N) : Fin (C.uses r).card ↪o Fin M :=
  (C.uses r).orderEmbOfFin rfl

@[simp] theorem occurrence_mem (r : Fin N) (i : Fin (C.uses r).card) :
    C.occurrence r i ∈ C.uses r := by
  exact Finset.orderEmbOfFin_mem _ _ _

theorem occurrence_touches (r : Fin N) (i : Fin (C.uses r).card) :
    C.control (C.occurrence r i) = r ∨ C.target (C.occurrence r i) = r := by
  simpa [uses] using C.occurrence_mem r i

/-- Sum type constructors keep every leaf distinct from every gate and from every other leaf. -/
abbrev Vertex (_C : Circuit N M) := Fin M ⊕ (Fin N × Bool)

def input (r : Fin N) : C.Vertex := Sum.inr (r, false)
def output (r : Fin N) : C.Vertex := Sum.inr (r, true)
def gate (q : Fin M) : C.Vertex := Sum.inl q

/-- Each segment of each strand is a separate edge identity. -/
abbrev Edge := (r : Fin N) × Fin ((C.uses r).card + 1)

/-- The input endpoint of the `i`th strand segment. -/
noncomputable def tail (e : C.Edge) : C.Vertex :=
  if h : e.2.val = 0 then C.input e.1
  else C.gate (C.occurrence e.1 ⟨e.2.val - 1, by omega⟩)

/-- The output endpoint of the `i`th strand segment. -/
noncomputable def head (e : C.Edge) : C.Vertex :=
  if h : e.2.val < (C.uses e.1).card then
    C.gate (C.occurrence e.1 ⟨e.2.val, h⟩)
  else C.output e.1

/-- Time is a potential, not a constraint on the undirected routes. -/
def time : C.Vertex → ℕ
  | Sum.inl q => q.val + 1
  | Sum.inr (_, false) => 0
  | Sum.inr (_, true) => M + 1

@[simp] theorem time_input (r : Fin N) : C.time (C.input r) = 0 := rfl
@[simp] theorem time_output (r : Fin N) : C.time (C.output r) = M + 1 := rfl
@[simp] theorem time_gate (q : Fin M) : C.time (C.gate q) = q.val + 1 := rfl

@[simp] theorem input_injective : Function.Injective C.input := by
  intro a b h
  simpa [input] using h

@[simp] theorem output_injective : Function.Injective C.output := by
  intro a b h
  simpa [output] using h

theorem input_ne_output (a b : Fin N) : C.input a ≠ C.output b := by
  simp [input, output]

theorem temporal_edge (e : C.Edge) : C.time (C.tail e) < C.time (C.head e) := by
  unfold tail head
  split_ifs with hz hn hn
  · simp [time, input, gate]
  · simp [time, input, output]
  · simp only [time_gate]
    have h := (C.occurrence e.1).strictMono (show
      (⟨e.2.val - 1, by omega⟩ : Fin (C.uses e.1).card) < ⟨e.2.val, hn⟩ by
      exact Nat.sub_lt (by omega) (by omega))
    exact Nat.add_lt_add_right h 1
  · simp only [time_gate, time_output]
    exact Nat.add_lt_add_right (C.occurrence e.1 ⟨e.2.val - 1, by omega⟩).isLt 1

theorem loop_free (e : C.Edge) : C.tail e ≠ C.head e := by
  intro h
  have := C.temporal_edge e
  rw [h] at this
  exact (lt_irrefl _ this)

/-- A source leaf has exactly its first strand segment and no incoming segment. -/
theorem tail_eq_input_iff (e : C.Edge) (r : Fin N) :
    C.tail e = C.input r ↔ e.1 = r ∧ e.2.val = 0 := by
  unfold tail
  split_ifs with h
  · simp [h, input]
  · simp [h, input, gate]

theorem head_ne_input (e : C.Edge) (r : Fin N) : C.head e ≠ C.input r := by
  unfold head
  split_ifs <;> simp [gate, input, output]

/-- Output leaves similarly have exactly their last strand segment. -/
theorem head_eq_output_iff (e : C.Edge) (r : Fin N) :
    C.head e = C.output r ↔ e.1 = r ∧ e.2.val = (C.uses e.1).card := by
  unfold head
  split_ifs with h
  · simp [gate, output]
    omega
  · simp [output]
    have he : e.2.val = (C.uses e.1).card := by omega
    simp [he]

theorem tail_ne_output (e : C.Edge) (r : Fin N) : C.tail e ≠ C.output r := by
  unfold tail
  split_ifs <;> simp [gate, input, output]

theorem vertex_count : Fintype.card C.Vertex = M + 2 * N := by
  simp [Vertex]
  omega

/-- Every two-register gate contributes exactly two strand occurrences. -/
theorem occurrence_count : ∑ r : Fin N, (C.uses r).card = 2 * M := by
  classical
  simp only [uses, Finset.card_filter]
  rw [Finset.sum_comm]
  have hgate : ∀ q : Fin M,
      ∑ r : Fin N, (if C.control q = r ∨ C.target q = r then 1 else 0) = 2 := by
    intro q
    have hp : ∀ r : Fin N,
        (if C.control q = r ∨ C.target q = r then 1 else 0) =
        (if C.control q = r then 1 else 0) + (if C.target q = r then 1 else 0) := by
      intro r
      by_cases hc : C.control q = r <;> by_cases ht : C.target q = r <;>
        simp [hc, ht]
      exact (C.distinct q (hc.trans ht.symm)).elim
    simp_rw [hp]
    rw [Finset.sum_add_distrib]
    simp
  simp_rw [hgate]
  simp [Nat.mul_comm]

theorem edge_count : Fintype.card C.Edge = 2 * M + N := by
  classical
  simp only [Edge, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_add_distrib, C.occurrence_count]
  simp

/-- The gate step applied to the complete, arbitrary input register vector. -/
def step (q : Fin M) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  Function.update x (C.target q) (x (C.target q) + x (C.control q))

/-- All register inputs are arguments; no register is initialized to zero. -/
def state (C : Circuit N M) (x : Fin N → ZMod 2) : ℕ → (Fin N → ZMod 2)
  | 0 => x
  | n + 1 => if h : n < M then C.step ⟨n, h⟩ (state C x n) else state C x n

@[simp] theorem state_zero (x : Fin N → ZMod 2) : C.state x 0 = x := rfl

theorem state_gate (x : Fin N → ZMod 2) (q : Fin M) :
    C.state x (q.val + 1) = C.step q (C.state x q.val) := by
  simp [state, q.isLt]

theorem state_unchanged (x : Fin N → ZMod 2) (a b : ℕ) (r : Fin N)
    (hab : a ≤ b)
    (hn : ∀ q : Fin M, a ≤ q.val → q.val < b → C.target q ≠ r) :
    C.state x a r = C.state x b r := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n han ih =>
    have hp : ∀ q : Fin M, a ≤ q.val → q.val < n → C.target q ≠ r := by
      intro q hqa hqn
      exact hn q hqa (by omega)
    rw [ih hp]
    simp only [state]
    split_ifs with h
    · simp only [step]
      rw [Function.update_of_ne (Ne.symm (hn ⟨n,h⟩ han (Nat.lt_succ_self n)))]
    · rfl

/-- Number of circuit steps preceding a segment's transmitted value. -/
noncomputable def startStep (e : C.Edge) : ℕ :=
  if h : e.2.val = 0 then 0
  else (C.occurrence e.1 ⟨e.2.val - 1, by omega⟩).val + 1

/-- Number of circuit steps preceding the segment's recipient. -/
noncomputable def endStep (e : C.Edge) : ℕ :=
  if h : e.2.val < (C.uses e.1).card then
    (C.occurrence e.1 ⟨e.2.val, h⟩).val
  else M

/-- The inverse ordinal position of a gate occurrence. -/
noncomputable def position (r : Fin N) (q : Fin M) (h : q ∈ C.uses r) :
    Fin (C.uses r).card :=
  ((C.uses r).orderIsoOfFin rfl).symm ⟨q, h⟩

@[simp] theorem occurrence_position (r : Fin N) (q : Fin M) (h : q ∈ C.uses r) :
    C.occurrence r (C.position r q h) = q := by
  exact congrArg Subtype.val (((C.uses r).orderIsoOfFin rfl).apply_symm_apply ⟨q,h⟩)

theorem no_use_inside_segment (e : C.Edge) (q : Fin M)
    (ha : C.startStep e ≤ q.val) (hb : q.val < C.endStep e) :
    q ∉ C.uses e.1 := by
  intro hq
  let i := C.position e.1 q hq
  have hi : C.occurrence e.1 i = q := C.occurrence_position e.1 q hq
  have hupper : i.val < e.2.val := by
    unfold endStep at hb
    split_ifs at hb with hk
    · have ho : C.occurrence e.1 i < C.occurrence e.1 ⟨e.2.val, hk⟩ := by
        simpa [hi] using hb
      exact (C.occurrence e.1).lt_iff_lt.mp ho
    · have he : e.2.val = (C.uses e.1).card := by omega
      simpa [he] using i.isLt
  have hlower : e.2.val ≤ i.val := by
    unfold startStep at ha
    split_ifs at ha with hk
    · omega
    · have ho : C.occurrence e.1 ⟨e.2.val - 1, by omega⟩ < C.occurrence e.1 i := by
        rw [hi]
        exact ha
      have hj := (C.occurrence e.1).lt_iff_lt.mp ho
      change e.2.val - 1 < i.val at hj
      omega
  omega

theorem startStep_le_endStep (e : C.Edge) : C.startStep e ≤ C.endStep e := by
  unfold startStep endStep
  split_ifs with hz hn hn
  · omega
  · omega
  · have h := (C.occurrence e.1).strictMono (show
      (⟨e.2.val - 1, by omega⟩ : Fin (C.uses e.1).card) < ⟨e.2.val, hn⟩ by
      exact Nat.sub_lt (by omega) (by omega))
    exact h
  · exact (C.occurrence e.1 ⟨e.2.val - 1, by omega⟩).isLt

/-- Actual value sent on a wire, for an arbitrary full source tuple. -/
noncomputable def wireValue (x : Fin N → ZMod 2) (e : C.Edge) : ZMod 2 :=
  C.state x (C.startStep e) e.1

/-- Every segment delivers the current register value to its next gate or final leaf. -/
theorem wireValue_at_recipient (x : Fin N → ZMod 2) (e : C.Edge) :
    C.wireValue x e = C.state x (C.endStep e) e.1 := by
  apply C.state_unchanged x _ _ _ (C.startStep_le_endStep e)
  intro q ha hb ht
  apply C.no_use_inside_segment e q ha hb
  simp [uses, ht]

/-- Incoming edge at a named occurrence; its identity retains its register. -/
noncomputable def incoming (q : Fin M) (r : Fin N) (h : q ∈ C.uses r) : C.Edge :=
  ⟨r, ⟨(C.position r q h).val, by have := (C.position r q h).isLt; omega⟩⟩

/-- Outgoing edge at the same occurrence. -/
noncomputable def outgoing (q : Fin M) (r : Fin N) (h : q ∈ C.uses r) : C.Edge :=
  ⟨r, ⟨(C.position r q h).val + 1, by have := (C.position r q h).isLt; omega⟩⟩

@[simp] theorem head_incoming (q : Fin M) (r : Fin N) (h : q ∈ C.uses r) :
    C.head (C.incoming q r h) = C.gate q := by
  change (if hi : (C.position r q h).val < (C.uses r).card then
    C.gate (C.occurrence r ⟨(C.position r q h).val,hi⟩) else C.output r) = C.gate q
  rw [dif_pos (C.position r q h).isLt]
  exact congrArg C.gate (C.occurrence_position r q h)

@[simp] theorem tail_outgoing (q : Fin M) (r : Fin N) (h : q ∈ C.uses r) :
    C.tail (C.outgoing q r h) = C.gate q := by
  simp only [tail, outgoing, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  congr 1
  exact C.occurrence_position r q h

@[simp] theorem value_incoming (x : Fin N → ZMod 2) (q : Fin M) (r : Fin N)
    (h : q ∈ C.uses r) :
    C.wireValue x (C.incoming q r h) = C.state x q.val r := by
  rw [C.wireValue_at_recipient]
  change C.state x (if hi : (C.position r q h).val < (C.uses r).card then
    (C.occurrence r ⟨(C.position r q h).val,hi⟩).val else M) r = _
  rw [dif_pos (C.position r q h).isLt]
  change C.state x (C.occurrence r (C.position r q h)).val r = _
  rw [C.occurrence_position]

@[simp] theorem value_outgoing (x : Fin N → ZMod 2) (q : Fin M) (r : Fin N)
    (h : q ∈ C.uses r) :
    C.wireValue x (C.outgoing q r h) = C.state x (q.val + 1) r := by
  simp only [wireValue, startStep, outgoing, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  change C.state x ((C.occurrence r (C.position r q h)).val + 1) r = _
  rw [C.occurrence_position]

theorem control_mem_uses (q : Fin M) : q ∈ C.uses (C.control q) := by simp [uses]
theorem target_mem_uses (q : Fin M) : q ∈ C.uses (C.target q) := by simp [uses]

/-- The actual wire transfer at every gate needs just its two received values.
No other source value is available as free side information. -/
theorem gate_local_equations (x : Fin N → ZMod 2) (q : Fin M) :
    C.wireValue x (C.outgoing q (C.control q) (C.control_mem_uses q)) =
      C.wireValue x (C.incoming q (C.control q) (C.control_mem_uses q)) ∧
    C.wireValue x (C.outgoing q (C.target q) (C.target_mem_uses q)) =
      C.wireValue x (C.incoming q (C.target q) (C.target_mem_uses q)) +
      C.wireValue x (C.incoming q (C.control q) (C.control_mem_uses q)) := by
  simp only [value_outgoing, value_incoming, state_gate, step]
  constructor
  · rw [Function.update_of_ne (C.distinct q)]
  · simp

/-- A wire arriving at a gate belongs to one of that gate's two registers. -/
theorem head_gate_touches (e : C.Edge) (q : Fin M) (h : C.head e = C.gate q) :
    C.control q = e.1 ∨ C.target q = e.1 := by
  unfold head at h
  split_ifs at h with hk
  · have he : C.occurrence e.1 ⟨e.2.val,hk⟩ = q := Sum.inl.inj h
    rw [← he]
    exact C.occurrence_touches e.1 _
  · simp [input, output, gate] at h

/-- The same incidence assertion for an outgoing wire, with no dependency restriction. -/
theorem tail_gate_touches (e : C.Edge) (q : Fin M) (h : C.tail e = C.gate q) :
    C.control q = e.1 ∨ C.target q = e.1 := by
  unfold tail at h
  split_ifs at h with hk
  · simp [input, output, gate] at h
  · have he : C.occurrence e.1 ⟨e.2.val - 1,by omega⟩ = q := Sum.inl.inj h
    rw [← he]
    exact C.occurrence_touches e.1 _

/-- No third incoming edge is concealed at a gate port. -/
theorem incoming_unique (e : C.Edge) (q : Fin M) (h : C.head e = C.gate q)
    (hu : q ∈ C.uses e.1) : e = C.incoming q e.1 hu := by
  rcases e with ⟨r,i⟩
  unfold head at h
  split_ifs at h with hk
  · have he : C.occurrence r ⟨i.val,hk⟩ = q := Sum.inl.inj h
    have hp : C.position r q hu = ⟨i.val,hk⟩ :=
      (C.occurrence r).injective ((C.occurrence_position r q hu).trans he.symm)
    change (⟨r,i⟩ : C.Edge) = ⟨r,⟨(C.position r q hu).val,_⟩⟩
    congr 1
    apply Fin.ext
    exact (congrArg Fin.val hp).symm
  · simp [input, output, gate] at h

/-- No third outgoing edge is concealed at a gate port. -/
theorem outgoing_unique (e : C.Edge) (q : Fin M) (h : C.tail e = C.gate q)
    (hu : q ∈ C.uses e.1) : e = C.outgoing q e.1 hu := by
  rcases e with ⟨r,i⟩
  unfold tail at h
  dsimp only at h
  split_ifs at h with hk
  · simp [input, output, gate] at h
  · have he : C.occurrence r ⟨i.val - 1,by omega⟩ = q := Sum.inl.inj h
    have hp : C.position r q hu = ⟨i.val - 1,by omega⟩ :=
      (C.occurrence r).injective ((C.occurrence_position r q hu).trans he.symm)
    change (⟨r,i⟩ : C.Edge) = ⟨r,⟨(C.position r q hu).val + 1,_⟩⟩
    congr 1
    apply Fin.ext
    have hh := congrArg Fin.val hp
    change (C.position r q hu).val = i.val - 1 at hh
    change i.val = (C.position r q hu).val + 1
    omega

/-- Distinct input ports remain distinct edge identities, even if their endpoints coincide. -/
theorem distinct_incoming (q : Fin M) :
    C.incoming q (C.control q) (C.control_mem_uses q) ≠
      C.incoming q (C.target q) (C.target_mem_uses q) := by
  intro h
  have := congrArg Sigma.fst h
  exact C.distinct q this

theorem distinct_outgoing (q : Fin M) :
    C.outgoing q (C.control q) (C.control_mem_uses q) ≠
      C.outgoing q (C.target q) (C.target_mem_uses q) := by
  intro h
  have := congrArg Sigma.fst h
  exact C.distinct q this

/-- All four graph-theoretic port passages are retained. In particular no assertion
requires the corresponding CNOT matrix entry to be nonzero. -/
theorem all_four_passages (q : Fin M) (a b : Bool) :
    C.head (if a then C.incoming q (C.control q) (C.control_mem_uses q)
      else C.incoming q (C.target q) (C.target_mem_uses q)) =
    C.tail (if b then C.outgoing q (C.control q) (C.control_mem_uses q)
      else C.outgoing q (C.target q) (C.target_mem_uses q)) := by
  cases a <;> cases b <;> simp

/-- The unique input edge carries only its own source coordinate. -/
theorem source_value (x : Fin N → ZMod 2) (r : Fin N) :
    C.wireValue x ⟨r, ⟨0, by omega⟩⟩ = x r := by
  simp [wireValue, startStep]

/-- The unique output edge recovers the final circuit register. -/
theorem sink_value (x : Fin N → ZMod 2) (r : Fin N) :
    C.wireValue x ⟨r, ⟨(C.uses r).card, by omega⟩⟩ = C.state x M r := by
  rw [C.wireValue_at_recipient]
  simp [endStep]

/-- All coordinates, including all workspace coordinates, are demanded.
The permutation premise remains an explicit algebra/compiler obligation. -/
theorem every_input_demanded_of_permutation
    (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → ZMod 2) (r : Fin N), C.state x M (P r) = x r)
    (x : Fin N → ZMod 2) (r : Fin N) :
    C.wireValue x ⟨P r, ⟨(C.uses (P r)).card, by omega⟩⟩ = x r := by
  rw [C.sink_value]
  exact hP x r

/-- A circuit cannot learn inputs from a different register-interaction class. -/
theorem state_respects_partition {A : Type*} (label : Fin N → A)
    (same : ∀ q, label (C.control q) = label (C.target q))
    (x y : Fin N → ZMod 2) (a : A)
    (hx : ∀ r, label r = a → x r = y r) :
    ∀ n r, label r = a → C.state x n r = C.state y n r := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro r hr
    simp only [state]
    split_ifs with hn
    · by_cases ht : r = C.target ⟨n,hn⟩
      · subst r
        simp only [step, Function.update_self]
        exact congrArg₂ (· + ·) (ih _ hr) (ih _ ((same ⟨n,hn⟩).trans hr))
      · simp only [step, Function.update_of_ne ht]
        exact ih r hr
    · exact ih r hr

/-- Correct permutation demands cannot cross a disconnected interaction class.
The proof distinguishes two full input tuples; no entropy premise is assumed. -/
theorem permutation_preserves_partition {A : Type*} (label : Fin N → A)
    (same : ∀ q, label (C.control q) = label (C.target q))
    (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → ZMod 2) (r : Fin N), C.state x M (P r) = x r)
    (r : Fin N) : label r = label (P r) := by
  by_contra hn
  let x : Fin N → ZMod 2 := Function.update (fun _ => 0) r 1
  let y : Fin N → ZMod 2 := fun _ => 0
  have hx : ∀ j, label j = label (P r) → x j = y j := by
    intro j hj
    have hjr : j ≠ r := by intro he; subst j; exact hn hj
    simp [x, y, Function.update_of_ne hjr]
  have he := C.state_respects_partition label same x y (label (P r)) hx M (P r) rfl
  rw [hP x r, hP y r] at he
  have : (1 : ZMod 2) = 0 := by simpa [x, y] using he
  exact one_ne_zero this

/-- First send on an edge occurs one round after its tail's gate time. -/
noncomputable def sendOffset (e : C.Edge) : ℕ := C.time (C.tail e) + 1

/-- Block starts are consecutive. No edge can carry two blocks in a round. -/
theorem no_edge_collision (e : C.Edge) (b₁ b₂ : ℕ)
    (h : b₁ + C.sendOffset e = b₂ + C.sendOffset e) : b₁ = b₂ := by omega

/-- A gate's outgoing send is strictly later than any incoming arrival. -/
theorem strict_local_causality (e f : C.Edge) (h : C.head e = C.tail f) :
    C.sendOffset e < C.sendOffset f := by
  unfold sendOffset
  have ht := C.temporal_edge e
  rw [h] at ht
  omega

theorem time_le_finish (v : C.Vertex) : C.time v ≤ M + 1 := by
  rcases v with q | ⟨r, b⟩
  · simp only [time]
    omega
  · cases b <;> simp [time]

theorem sendOffset_le (e : C.Edge) : C.sendOffset e ≤ M + 1 := by
  have h := C.temporal_edge e
  have hh := C.time_le_finish (C.head e)
  unfold sendOffset
  omega

/-- The bound is independent of the number of blocks. It bounds holding time of an
incoming value before any local output requiring it. -/
theorem finite_buffer_delay (e f : C.Edge) (h : C.head e = C.tail f) :
    C.sendOffset f - C.sendOffset e ≤ M + 1 := by
  have := C.sendOffset_le f
  omega

/-- All transmissions for B blocks fit a fixed additive-delay window. -/
theorem block_finish_bound (B : ℕ) (b : Fin B) (e : C.Edge) :
    b.val + C.sendOffset e ≤ B + M := by
  have := C.sendOffset_le e
  omega

/-- Received values not yet consumed at a gate. Block identity is fixed schedule metadata. -/
noncomputable def buffered (B : ℕ) (e f : C.Edge) (round : ℕ) : Finset (Fin B) :=
  Finset.univ.filter fun b => b.val + C.sendOffset e ≤ round ∧ round < b.val + C.sendOffset f

/-- At most M+1 bits are held per incoming port, independently of the number of blocks. -/
theorem buffer_occupancy_bound (B : ℕ) (e f : C.Edge) (round : ℕ) :
    (C.buffered B e f round).card ≤ M + 1 := by
  classical
  have hcard : (C.buffered B e f round).card ≤ (Finset.range (M + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun b : Fin B => round - b.val)
    · intro b hb
      have hh := (Finset.mem_filter.mp hb).2
      have ho := C.sendOffset_le f
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro b₁ hb₁ b₂ hb₂ he
      change round - b₁.val = round - b₂.val at he
      have h₁ := (Finset.mem_filter.mp hb₁).2
      have h₂ := (Finset.mem_filter.mp hb₂).2
      apply Fin.ext
      omega
  simpa using hcard

/-- Every block supplies an arbitrary full register vector, including all workspace. -/
noncomputable def pipelineMessage (B : ℕ) (X : Fin B → Fin N → ZMod 2)
    (b : Fin B) (e : C.Edge) : ZMod 2 := C.wireValue (X b) e

noncomputable def pipelineRound (B : ℕ) (b : Fin B) (e : C.Edge) : ℕ :=
  b.val + C.sendOffset e

/-- Each shared undirected edge carries at most one bit per round. -/
theorem pipeline_capacity (B : ℕ) (e : C.Edge) :
    Function.Injective (fun b : Fin B => C.pipelineRound B b e) := by
  intro b₁ b₂ h
  apply Fin.ext
  exact C.no_edge_collision e b₁.val b₂.val h

theorem pipeline_causal (B : ℕ) (b : Fin B) (e f : C.Edge)
    (h : C.head e = C.tail f) : C.pipelineRound B b e < C.pipelineRound B b f := by
  have := C.strict_local_causality e f h
  unfold pipelineRound
  omega

/-- All independent source coordinates are recovered at their distinct permuted leaves. -/
theorem pipeline_correct_of_permutation (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → ZMod 2) (r : Fin N), C.state x M (P r) = x r)
    (X : Fin B → Fin N → ZMod 2) (b : Fin B) (r : Fin N) :
    C.pipelineMessage B X b ⟨P r, ⟨(C.uses (P r)).card, by omega⟩⟩ = X b r :=
  C.every_input_demanded_of_permutation P hP (X b) r

/-- Gate encoding uses exactly its two received symbols from that block. -/
theorem pipeline_local (B : ℕ) (X : Fin B → Fin N → ZMod 2) (b : Fin B) (q : Fin M) :
    C.pipelineMessage B X b (C.outgoing q (C.control q) (C.control_mem_uses q)) =
      C.pipelineMessage B X b (C.incoming q (C.control q) (C.control_mem_uses q)) ∧
    C.pipelineMessage B X b (C.outgoing q (C.target q) (C.target_mem_uses q)) =
      C.pipelineMessage B X b (C.incoming q (C.target q) (C.target_mem_uses q)) +
      C.pipelineMessage B X b (C.incoming q (C.control q) (C.control_mem_uses q)) :=
  C.gate_local_equations (X b) q

theorem pipeline_finish (B : ℕ) (b : Fin B) (e : C.Edge) :
    C.pipelineRound B b e ≤ B + M := C.block_finish_bound B b e

/-- Undirected connectivity is the equivalence closure of the actual wire incidences. -/
def wireRelation (u v : C.Vertex) : Prop := ∃ e : C.Edge, C.tail e = u ∧ C.head e = v
abbrev Reach := Relation.EqvGen C.wireRelation

theorem reach_edge (e : C.Edge) : C.Reach (C.tail e) (C.head e) :=
  Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩

theorem adjacent_segments (r : Fin N) (i : Fin (C.uses r).card) :
    C.head ⟨r,⟨i.val,by omega⟩⟩ = C.tail ⟨r,⟨i.val + 1,by omega⟩⟩ := by
  simp [head, tail, i.isLt]

theorem input_reaches_tail (e : C.Edge) : C.Reach (C.input e.1) (C.tail e) := by
  rcases e with ⟨r,i⟩
  have aux : ∀ k (hk : k ≤ (C.uses r).card),
      C.Reach (C.input r) (C.tail ⟨r,⟨k,by omega⟩⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [tail, ↓reduceDIte]
      exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hlt : k < (C.uses r).card := by omega
      have hprev := ih (by omega)
      have hstep := C.reach_edge ⟨r,⟨k,by omega⟩⟩
      have hh := C.adjacent_segments r ⟨k,hlt⟩
      rw [← hh]
      exact Relation.EqvGen.trans _ _ _ hprev hstep
  exact aux i.val (by omega)

theorem input_reaches_output (r : Fin N) : C.Reach (C.input r) (C.output r) := by
  let e : C.Edge := ⟨r,⟨(C.uses r).card,by omega⟩⟩
  have h := Relation.EqvGen.trans _ _ _ (C.input_reaches_tail e) (C.reach_edge e)
  simpa [e, head] using h

theorem input_reaches_gate (q : Fin M) (r : Fin N) (h : q ∈ C.uses r) :
    C.Reach (C.input r) (C.gate q) := by
  have hh := Relation.EqvGen.trans _ _ _
    (C.input_reaches_tail (C.incoming q r h)) (C.reach_edge (C.incoming q r h))
  change C.Reach (C.input r) (C.head (C.incoming q r h)) at hh
  rw [C.head_incoming] at hh
  exact hh

/-- Actual graph components, as opposed to an arbitrary externally supplied partition. -/
def sourceComponent (r : Fin N) : Quotient (Relation.EqvGen.setoid C.wireRelation) :=
  Quotient.mk _ (C.input r)

theorem gate_same_component (q : Fin M) :
    C.sourceComponent (C.control q) = C.sourceComponent (C.target q) := by
  apply Quotient.sound
  exact Relation.EqvGen.trans _ _ _
    (C.input_reaches_gate q (C.control q) (C.control_mem_uses q))
    (Relation.EqvGen.symm _ _ (C.input_reaches_gate q (C.target q) (C.target_mem_uses q)))

/-- Every permutation demand has its two terminal leaves in one actual wire component. -/
theorem demand_connected_of_permutation (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → ZMod 2) (r : Fin N), C.state x M (P r) = x r)
    (r : Fin N) : C.Reach (C.input r) (C.output (P r)) := by
  have hc := C.permutation_preserves_partition C.sourceComponent C.gate_same_component P hP r
  have hr : C.Reach (C.input r) (C.input (P r)) := Quotient.exact hc
  exact Relation.EqvGen.trans _ _ _ hr (C.input_reaches_output (P r))

end Circuit

/- Every original edge receives its own private middle vertex. -/
namespace PrivateSubdivision

variable {V E : Type*} (tail head : E → V)

abbrev Vertex := V ⊕ E
abbrev Edge := E × Bool

def subTail : Edge (E := E) → Vertex (V := V) (E := E)
  | (e, false) => Sum.inl (tail e)
  | (e, true) => Sum.inr e

def subHead : Edge (E := E) → Vertex (V := V) (E := E)
  | (e, false) => Sum.inr e
  | (e, true) => Sum.inl (head e)

theorem sub_loop_free (a : Edge (E := E)) : subTail tail a ≠ subHead head a := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [subTail, subHead]

/-- Even parallel original edges become distinct simple-graph edges. -/
theorem no_parallel_halves (hloop : ∀ e, tail e ≠ head e)
    (a b : Edge (E := E))
    (h : (subTail tail a = subTail tail b ∧ subHead head a = subHead head b) ∨
      (subTail tail a = subHead head b ∧ subHead head a = subTail tail b)) : a = b := by
  rcases a with ⟨e,a⟩
  rcases b with ⟨f,b⟩
  cases a <;> cases b <;> simp only [subTail, subHead, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false, false_or,
    Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_true] at *
  · exact h.2
  · rcases h with ⟨h₁,h₂⟩
    subst f
    exact (hloop e h₁).elim
  · rcases h with ⟨h₁,h₂⟩
    subst f
    exact (hloop e h₂.symm).elim
  · exact h.1

theorem edge_count [Fintype E] : Fintype.card (Edge (E := E)) = 2 * Fintype.card E := by
  simp [Edge, Nat.mul_comm]

theorem vertex_count [Fintype V] [Fintype E] :
    Fintype.card (Vertex (V := V) (E := E)) = Fintype.card V + Fintype.card E := by
  simp [Vertex]

/-- Subdivision only introduces a relay, whose symbol is the original edge symbol. -/
def relayValue {S : Type*} (value : E → S) (a : Edge (E := E)) : S := value a.1

theorem relay_eq {S : Type*} (value : E → S) (e : E) :
    relayValue value (e, false) = relayValue value (e, true) := rfl

end PrivateSubdivision

/-- Source-cut bound with an explicit transcript-factorization premise. A theorem
for every interactive protocol also needs the locality-to-transcript implication. -/
theorem binary_leaf_cut_bound_of_transcript_decoder (B R : ℕ)
    (encode : (Fin B → Bool) → (Fin R → Bool))
    (decode : (Fin R → Bool) → (Fin B → Bool))
    (correct : ∀ x, decode (encode x) = x) : B ≤ R := by
  have hi : Function.Injective encode := Function.LeftInverse.injective correct
  have hc := Fintype.card_le_of_injective encode hi
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

end LiLi.WireNetwork
