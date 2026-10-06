import WireCode
import SubdivisionCode
import InputFamilyProduct

/-! Restrict a real causal code to an edge-closed vertex subset. Inputs outside
the subset are set to zero through an explicit linear injection. Retained
transmissions use only retained local information, proved from coefficient
locality. This is not an assumed block-diagonal transfer principle. -/
namespace LiLi.ComponentCode
open LiLi.InputFamily
open scoped BigOperators

section Restriction
variable {V E I : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)
  (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))

abbrev Vertex := {v : V // A v}
abbrev Edge := {e : E // A (G.endpoint e false)}
abbrev Input := {i : I // A (source i)}
abbrev Event := {e : Fin C.eventCount // A (G.endpoint (C.edge e) (C.direction e))}

include closed in
theorem endpoint_allowed (e : E) (b d : Bool) (h : A (G.endpoint e b)) : A (G.endpoint e d) := by
  cases b <;> cases d
  · exact h
  · exact (closed e).mp h
  · exact (closed e).mpr h
  · exact h

def graph : EdgeGraph (Vertex A) (Edge (G := G) A) where
  endpoint e b := ⟨G.endpoint e.1 b, endpoint_allowed A closed e.1 false b e.2⟩
  loopless e h := G.loopless e.1 (congrArg Subtype.val h)

def restrictedSource (i : Input (source := source) A) : Vertex A := ⟨source i.1,i.2⟩
def restrictedSink (inside : ∀ i, A (source i) → A (sink i))
    (i : Input (source := source) A) : Vertex A := ⟨sink i.1,inside i.1 i.2⟩

noncomputable def extension : (Input (source := source) A → Bit) →ₗ[Bit] (I → Bit) :=
  LinearMap.pi fun i => if h : A (source i) then LinearMap.proj ⟨i,h⟩ else 0

theorem projection_extension (i : I) (hi : A (source i)) :
    (LinearMap.proj i).comp (extension A) = LinearMap.proj (⟨i,hi⟩ : Input A) := by
  apply LinearMap.ext
  intro x
  simp [extension, hi]

noncomputable def eventAt : Fin (Fintype.card (Event C A)) ≃ Event C A := (Fintype.equivFin _).symm
noncomputable def eventIndex (e : Event C A) : Fin (Fintype.card (Event C A)) := (eventAt C A).symm e
@[simp] theorem eventAt_index (e : Event C A) : eventAt C A (eventIndex C A e) = e := Equiv.apply_symm_apply _ _

noncomputable def eventTime (p : Fin (Fintype.card (Event C A))) : Fin T := C.time (eventAt C A p).1
noncomputable def eventDirection (p : Fin (Fintype.card (Event C A))) : Bool := C.direction (eventAt C A p).1
noncomputable def eventEdge (p : Fin (Fintype.card (Event C A))) : Edge (G := G) A :=
  ⟨C.edge (eventAt C A p).1,
    endpoint_allowed A closed _ _ false (eventAt C A p).2⟩
noncomputable def eventPayload (p : Fin (Fintype.card (Event C A))) : LinearForm (Input (source := source) A) :=
  (C.payload (eventAt C A p).1).comp (extension A)

noncomputable def Known (v : Vertex A) (t : ℕ) : Submodule Bit (LinearForm (Input (source := source) A)) :=
  localKnowledge (restrictedSource A)
    (fun p => (graph A closed).endpoint (eventEdge C A closed p) (!(eventDirection C A p)))
    (fun p => (eventTime C A p).val) (eventPayload C A) v t

theorem source_known (v : Vertex A) (t : ℕ) (i : I) (hi : A (source i))
    (he : source i = v.1) : (LinearMap.proj i).comp (extension A) ∈ Known C A closed v t := by
  rw [projection_extension A i hi]
  have hv : restrictedSource A ⟨i,hi⟩ = v := Subtype.ext he
  rw [← hv]
  exact localKnowledge_source (restrictedSource A)
    (fun p => (graph A closed).endpoint (eventEdge C A closed p) (!(eventDirection C A p)))
    (fun p => (eventTime C A p).val) (eventPayload C A) ⟨i,hi⟩ t

theorem received_known (v : Vertex A) (t : ℕ) (e : Event C A)
    (he : G.endpoint (C.edge e.1) (!(C.direction e.1)) = v.1)
    (ht : (C.time e.1).val < t) : (C.payload e.1).comp (extension A) ∈ Known C A closed v t := by
  have hh := localKnowledge_received (restrictedSource A)
    (fun p => (graph A closed).endpoint (eventEdge C A closed p) (!(eventDirection C A p)))
    (fun p => (eventTime C A p).val) (eventPayload C A) (eventIndex C A e)
    (by simpa [eventTime] using ht)
  have hv : (graph A closed).endpoint (eventEdge C A closed (eventIndex C A e))
      (!(eventDirection C A (eventIndex C A e))) = v := by
    apply Subtype.ext
    simpa [graph, eventEdge, eventDirection] using he
  rw [hv] at hh
  simpa only [Known, eventPayload, eventAt_index] using hh

theorem send_known (p : Fin (Fintype.card (Event C A))) :
    eventPayload C A p ∈ Known C A closed
      ((graph A closed).endpoint (eventEdge C A closed p) (eventDirection C A p)) (eventTime C A p).val := by
  apply C.substituted_payload_mem (extension A)
  · intro i hi
    have he := C.source_local (eventAt C A p).1 i hi
    have ha : A (source i) := he.symm ▸ (eventAt C A p).2
    exact source_known C A closed _ _ i ha he
  · intro e he
    have hl := C.predecessor_local (eventAt C A p).1 e he
    have har : A (G.endpoint (C.edge e) (!(C.direction e))) := hl.1.symm ▸ (eventAt C A p).2
    have has : A (G.endpoint (C.edge e) (C.direction e)) := endpoint_allowed A closed _ _ _ har
    exact received_known C A closed _ _ ⟨e,has⟩ hl.1 hl.2

theorem decode_known (inside : ∀ i, A (source i) → A (sink i)) (i : Input (source := source) A) :
    LinearMap.proj i ∈ Known C A closed (restrictedSink A inside i) T := by
  rw [← projection_extension A i.1 i.2]
  apply C.substituted_decoder_mem (extension A)
  · intro j hj
    have he := C.decoder_source_local i.1 j hj
    have ha : A (source j) := he.symm ▸ inside i.1 i.2
    exact source_known C A closed _ _ j ha he
  · intro e he
    have hl := C.decoder_event_local i.1 e he
    have har : A (G.endpoint (C.edge e) (!(C.direction e))) := hl.symm ▸ inside i.1 i.2
    have has : A (G.endpoint (C.edge e) (C.direction e)) := endpoint_allowed A closed _ _ _ har
    exact received_known C A closed _ _ ⟨e,has⟩ hl (C.time e).isLt

theorem event_budget : Function.Injective
    (fun p => (eventTime C A p, eventEdge C A closed p, eventDirection C A p)) := by
  intro p q h
  apply (eventAt C A).injective
  apply Subtype.ext
  apply C.fullDuplexBudget
  have ht := congrArg (fun z => z.1) h
  have he := congrArg (fun z => z.2.1.val) h
  have hd := congrArg (fun z => z.2.2) h
  exact Prod.ext ht (Prod.ext he hd)

/-- Restriction to an actual edge-closed subset, with no additional source information. -/
noncomputable def restrict (inside : ∀ i, A (source i) → A (sink i)) :
    CausalBinaryCode (graph A closed) (restrictedSource A) (restrictedSink A inside) T :=
  CausalBinaryCode.ofLocalKnowledge (graph A closed) (restrictedSource A) (restrictedSink A inside)
    T (Fintype.card (Event C A)) (eventTime C A) (eventEdge C A closed) (eventDirection C A)
    (eventPayload C A) (event_budget C A closed) (send_known C A closed) (decode_known C A closed inside)

theorem restrict_shared (inside : ∀ i, A (source i) → A (sink i)) (hShared : C.SharedCapacity) :
    (restrict C A closed inside).SharedCapacity := by
  intro p q h
  apply (eventAt C A).injective
  apply Subtype.ext
  apply hShared
  exact Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.val) h)

end Restriction

section Blocks
variable {V E : Type*} {G : EdgeGraph V E} {K B duration : ℕ}
  (D : WireCode.BlockProtocol G K B duration)
  (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))
  (inside : ∀ r, A (D.sessionSource r) → A (D.sessionSink r))

abbrev SelectedSession := {r : Fin K // A (D.sessionSource r)}
noncomputable def selectedAt : Fin (Fintype.card (SelectedSession D A)) ≃ SelectedSession D A :=
  (Fintype.equivFin _).symm

/-- Reindex selected macro-sessions without multiplying their count by B. -/
noncomputable def microEquiv :
    (Fin B × Fin (Fintype.card (SelectedSession D A))) ≃
      Input (source := fun i : Fin B × Fin K => D.sessionSource i.2) A where
  toFun i := ⟨(i.1,(selectedAt D A i.2).1),(selectedAt D A i.2).2⟩
  invFun i := (i.1.1,(selectedAt D A).symm ⟨i.1.2,i.2⟩)
  left_inv i := by rcases i with ⟨b,r⟩; simp
  right_inv i := by apply Subtype.ext; simp

/-- Restriction of an actual N-session block protocol to an edge-closed set.
The duration and bits per session are unchanged; only its session index set shrinks. -/
noncomputable def blockProtocol :
    WireCode.BlockProtocol (graph A closed) (Fintype.card (SelectedSession D A)) B duration where
  sessionSource r := ⟨D.sessionSource (selectedAt D A r).1,(selectedAt D A r).2⟩
  sessionSink r := ⟨D.sessionSink (selectedAt D A r).1,inside _ (selectedAt D A r).2⟩
  terminals_injective := by
    intro p q h
    have hv := congrArg Subtype.val h
    have he : ((selectedAt D A p.1).1,p.2) = ((selectedAt D A q.1).1,q.2) :=
      D.terminals_injective (by simpa only [apply_ite] using hv)
    apply Prod.ext
    · apply (selectedAt D A).injective
      apply Subtype.ext
      exact congrArg Prod.fst he
    · exact congrArg (fun z : Fin K × Bool => z.2) he
  code := (restrict D.code A closed (fun i hi => inside i.2 hi)).reindexSessions (microEquiv D A)
  shared := by
    exact restrict_shared D.code A closed (fun i hi => inside i.2 hi) D.shared

@[simp] theorem blockProtocol_rate :
    (blockProtocol D A closed inside).rate = D.rate := rfl

end Blocks

section Connectivity
variable {V E : Type*} (G : EdgeGraph V E)

def component (root : V) (v : V) : Prop := (G.deleted (∅ : Set E)).Reachable root v

theorem component_closed (root : V) (e : E) :
    component G root (G.endpoint e false) ↔ component G root (G.endpoint e true) := by
  have ha : (G.deleted (∅ : Set E)).Adj (G.endpoint e false) (G.endpoint e true) :=
    ⟨e,by simp,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩

variable (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))

include closed in
theorem adjacency_preserves {u v : V} (h : (G.deleted (∅ : Set E)).Adj u v) (hu : A u) : A v := by
  rcases h with ⟨e,he,h|h⟩
  · have hf : A (G.endpoint e false) := h.1.symm ▸ hu
    exact h.2 ▸ (closed e).mp hf
  · have ht : A (G.endpoint e true) := h.1.symm ▸ hu
    exact h.2 ▸ (closed e).mpr ht

theorem restricted_adj (u v : Vertex A) (h : (G.deleted (∅ : Set E)).Adj u.1 v.1) :
    ((graph A closed).deleted (∅ : Set (Edge (G := G) A))).Adj u v := by
  rcases h with ⟨e,he,h|h⟩
  · have hf : A (G.endpoint e false) := h.1.symm ▸ u.2
    exact ⟨⟨e,hf⟩,by simp,Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩⟩
  · have hf : A (G.endpoint e false) := h.2.symm ▸ v.2
    exact ⟨⟨e,hf⟩,by simp,Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩⟩

theorem restricted_reachable {u v : V} (hu : A u) (hv : A v)
    (h : (G.deleted (∅ : Set E)).Reachable u v) :
    ((graph A closed).deleted (∅ : Set (Edge (G := G) A))).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u w v h p ih =>
    have hw := adjacency_preserves G A closed h hu
    exact (restricted_adj G A closed ⟨u,hu⟩ ⟨w,hw⟩ h).reachable.trans (ih hw hv)

/-- The actual induced graph on a graph-theoretic component is connected. -/
theorem component_graph_connected (root : V) [DecidablePred (component G root)] :
    ((graph (component G root) (component_closed G root)).deleted
      (∅ : Set (Edge (G := G) (component G root)))).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root,SimpleGraph.Reachable.refl _⟩,?_⟩
  intro v
  exact restricted_reachable G (component G root) (component_closed G root) _ v.2 v.2

/-- Passing to an induced component cannot introduce loops or parallel pairs. -/
theorem restricted_simple
    (simple : ∀ a b : E,
      ((G.endpoint a false = G.endpoint b false ∧ G.endpoint a true = G.endpoint b true) ∨
       (G.endpoint a false = G.endpoint b true ∧ G.endpoint a true = G.endpoint b false)) → a = b)
    (a b : Edge (G := G) A)
    (h : (((graph A closed).endpoint a false = (graph A closed).endpoint b false ∧
      (graph A closed).endpoint a true = (graph A closed).endpoint b true) ∨
      ((graph A closed).endpoint a false = (graph A closed).endpoint b true ∧
      (graph A closed).endpoint a true = (graph A closed).endpoint b false))) : a = b := by
  apply Subtype.ext
  apply simple
  rcases h with h | h
  · exact Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
  · exact Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩

end Connectivity

section ActualWireComponents
open LiLi.WireNetwork
variable {N M : ℕ} (C : Circuit N M)

theorem wire_reach_to_graph {u v : C.Vertex} (h : C.Reach u v) :
    ((WireCode.graph C).deleted (∅ : Set C.Edge)).Reachable u v := by
  induction h with
  | rel u v h =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact SimpleGraph.Adj.reachable ⟨e,by simp,Or.inl ⟨rfl,rfl⟩⟩
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem wire_pairs_inside (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (root : C.Vertex) (r : Fin N)
    (hr : component (WireCode.graph C) root (C.input r)) :
    component (WireCode.graph C) root (C.output (P r)) :=
  hr.trans (wire_reach_to_graph C (C.demand_connected_of_permutation P hP r))

/-- An actual component-restricted protocol for each B, with unchanged rate. -/
noncomputable def wireComponentProtocol (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (root : C.Vertex) := by
  classical
  exact blockProtocol (WireCode.blockProtocol C B P hP)
    (component (WireCode.graph C) root) (component_closed (WireCode.graph C) root)
    (wire_pairs_inside C P hP root)

/-- Every old wire incidence is realized by its two real subdivided edges. -/
theorem wire_reach_to_subdivision {u v : C.Vertex} (h : C.Reach u v) :
    ((SubdivisionCode.graph C).deleted (∅ : Set (SubdivisionCode.Edge C))).Reachable
      (Sum.inl u) (Sum.inl v) := by
  induction h with
  | rel u v h =>
    obtain ⟨e,rfl,rfl⟩ := h
    have h₁ : ((SubdivisionCode.graph C).deleted (∅ : Set (SubdivisionCode.Edge C))).Adj
        (Sum.inl (C.tail e)) (Sum.inr e) := ⟨(e,false),by simp,Or.inl ⟨rfl,rfl⟩⟩
    have h₂ : ((SubdivisionCode.graph C).deleted (∅ : Set (SubdivisionCode.Edge C))).Adj
        (Sum.inr e) (Sum.inl (C.head e)) := ⟨(e,true),by simp,Or.inl ⟨rfl,rfl⟩⟩
    exact h₁.reachable.trans h₂.reachable
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem subdivision_pairs_inside (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (root : SubdivisionCode.Vertex C) (r : Fin N)
    (hr : component (SubdivisionCode.graph C) root (Sum.inl (C.input r))) :
    component (SubdivisionCode.graph C) root (Sum.inl (C.output (P r))) :=
  hr.trans (wire_reach_to_subdivision C (C.demand_connected_of_permutation P hP r))

/-- An actual finite code on a connected simple component, at unchanged rate. -/
noncomputable def subdivisionComponentProtocol (B : ℕ) (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), C.state x M (P r) = x r)
    (root : SubdivisionCode.Vertex C) := by
  classical
  exact blockProtocol (SubdivisionCode.blockProtocol C B P hP)
    (component (SubdivisionCode.graph C) root) (component_closed (SubdivisionCode.graph C) root)
    (subdivision_pairs_inside C P hP root)

end ActualWireComponents

#print axioms restrict
#print axioms blockProtocol
#print axioms component_graph_connected
#print axioms wireComponentProtocol
#print axioms subdivisionComponentProtocol

end LiLi.ComponentCode
