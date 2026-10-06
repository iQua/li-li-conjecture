import Generalizations.Graph.SplitGraph
import Mathlib.Data.Finset.Card

/-! Actual incident-edge counts for split gates and terminal leaves. -/

namespace LiLi.Generalizations.Graph.Split

open LiLi.WireNetwork

variable {N M : ℕ} (C : Circuit N M)

noncomputable def incident (v : Vertex C) : Finset (Edge C) := by
  classical
  exact Finset.univ.filter (fun e => tail C e = v ∨ head C e = v)

@[simp] theorem mem_incident (v : Vertex C) (e : Edge C) :
    e ∈ incident C v ↔ tail C e = v ∨ head C e = v := by
  classical
  simp [incident]

theorem gate_register_mem (q : Fin M) (b : Bool) :
    q ∈ C.uses (register C (gate C q b)) := by
  cases b
  · exact C.control_mem_uses q
  · exact C.target_mem_uses q

noncomputable def gateIncoming (q : Fin M) (b : Bool) : C.Edge :=
  C.incoming q (register C (gate C q b)) (gate_register_mem C q b)

noncomputable def gateOutgoing (q : Fin M) (b : Bool) : C.Edge :=
  C.outgoing q (register C (gate C q b)) (gate_register_mem C q b)

theorem wireTail_eq_gate_unique (e : C.Edge) (q : Fin M) (b : Bool)
    (h : wireTail C e = gate C q b) : e = gateOutgoing C q b := by
  have ht : C.tail e = C.gate q := by simpa using congrArg (project C) h
  have hr : e.1 = register C (gate C q b) := by
    simpa using congrArg (register C) h
  have hu : q ∈ C.uses e.1 := by rw [hr]; exact gate_register_mem C q b
  have he := C.outgoing_unique e q ht hu
  simpa only [hr, gateOutgoing] using he

theorem wireHead_eq_gate_unique (e : C.Edge) (q : Fin M) (b : Bool)
    (h : wireHead C e = gate C q b) : e = gateIncoming C q b := by
  have ht : C.head e = C.gate q := by simpa using congrArg (project C) h
  have hr : e.1 = register C (gate C q b) := by
    simpa using congrArg (register C) h
  have hu : q ∈ C.uses e.1 := by rw [hr]; exact gate_register_mem C q b
  have he := C.incoming_unique e q ht hu
  simpa only [hr, gateIncoming] using he

theorem incident_gate_card_le (q : Fin M) (b : Bool) :
    (incident C (gate C q b)).card ≤ 3 := by
  classical
  have hs : incident C (gate C q b) ⊆
      {Sum.inl (gateIncoming C q b), Sum.inl (gateOutgoing C q b), Sum.inr q} := by
    intro e he
    rw [mem_incident] at he
    cases e with
    | inl e =>
      rcases he with ht | hh
      · have hu := wireTail_eq_gate_unique C e q b ht
        simp [hu]
      · have hu := wireHead_eq_gate_unique C e q b hh
        simp [hu]
    | inr p =>
      rcases he with ht | hh
      · have hp : p = q := congrArg Prod.fst (Sum.inl.inj ht)
        simp [hp]
      · have hp : p = q := congrArg Prod.fst (Sum.inl.inj hh)
        simp [hp]
  exact (Finset.card_le_card hs).trans Finset.card_le_three

noncomputable def firstWire (r : Fin N) : C.Edge := ⟨r, ⟨0, by omega⟩⟩
noncomputable def lastWire (r : Fin N) : C.Edge :=
  ⟨r, ⟨(C.uses r).card, by omega⟩⟩

theorem wireTail_eq_input_unique (e : C.Edge) (r : Fin N)
    (h : wireTail C e = input C r) : e = firstWire C r := by
  have hp : C.tail e = C.input r := by simpa using congrArg (project C) h
  obtain ⟨hr, hi⟩ := (C.tail_eq_input_iff e r).mp hp
  rcases e with ⟨s, i⟩
  dsimp only at hr hi
  subst s
  unfold firstWire
  congr 1
  exact Fin.ext hi

theorem wireHead_eq_output_unique (e : C.Edge) (r : Fin N)
    (h : wireHead C e = output C r) : e = lastWire C r := by
  have hp : C.head e = C.output r := by simpa using congrArg (project C) h
  obtain ⟨hr, hi⟩ := (C.head_eq_output_iff e r).mp hp
  rcases e with ⟨s, i⟩
  dsimp only at hr hi
  subst s
  unfold lastWire
  congr 1
  exact Fin.ext hi

theorem incident_input (r : Fin N) :
    incident C (input C r) = {Sum.inl (firstWire C r)} := by
  classical
  ext e
  rw [mem_incident, Finset.mem_singleton]
  cases e with
  | inl e =>
    constructor
    · intro h
      rcases h with ht | hh
      · exact congrArg Sum.inl (wireTail_eq_input_unique C e r ht)
      · have hp : C.head e = C.input r := by simpa [head] using congrArg (project C) hh
        exact (C.head_ne_input e r hp).elim
    · intro h
      have he := Sum.inl.inj h
      subst e
      left
      rfl
  | inr q => simp [tail, head, gate, input]

theorem incident_output (r : Fin N) :
    incident C (output C r) = {Sum.inl (lastWire C r)} := by
  classical
  ext e
  rw [mem_incident, Finset.mem_singleton]
  cases e with
  | inl e =>
    constructor
    · intro h
      rcases h with ht | hh
      · have hp : C.tail e = C.output r := by simpa [tail] using congrArg (project C) ht
        exact (C.tail_ne_output e r hp).elim
      · exact congrArg Sum.inl (wireHead_eq_output_unique C e r hh)
    · intro h
      have he := Sum.inl.inj h
      subst e
      right
      simp [head, wireHead, lastWire, Circuit.head, liftEndpoint, output, Circuit.output]
  | inr q => simp [tail, head, gate, output]

theorem input_is_leaf (r : Fin N) : (incident C (input C r)).card = 1 := by
  classical
  rw [incident_input]
  simp

theorem output_is_leaf (r : Fin N) : (incident C (output C r)).card = 1 := by
  classical
  rw [incident_output]
  simp

/-- This counts actual physical edge identities incident to each vertex. -/
theorem maximum_degree_three (v : Vertex C) : (incident C v).card ≤ 3 := by
  rcases v with ⟨q, b⟩ | ⟨r, b⟩
  · exact incident_gate_card_le C q b
  · cases b
    · rw [show (Sum.inr (r, false) : Vertex C) = input C r from rfl, input_is_leaf]
      omega
    · rw [show (Sum.inr (r, true) : Vertex C) = output C r from rfl, output_is_leaf]
      omega

#print axioms maximum_degree_three
#print axioms input_is_leaf
#print axioms output_is_leaf

end LiLi.Generalizations.Graph.Split
