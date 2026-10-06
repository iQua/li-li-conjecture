import ComponentCode
import Generalizations.Code.IntegralLocalKnowledge

/-!
Actual component restriction of integral causal codes.  The graph and terminal
subtypes are the original project's component construction.  Source-to-sink
connectivity is derived from strict causality and integer exactness.
-/
namespace LiLi.Generalizations.Code.IntegralComponentCode
open LiLi.InputFamily
open LiLi.ComponentCode
open scoped BigOperators
set_option maxHeartbeats 1000000

section Connectivity
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)
  (A : V → Prop)
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))

include closed in
/-- A coordinate initially inside a closed set cannot occur in a payload outside it. -/
theorem payload_zero_outside (i : I) (hi : A (source i)) (e : Fin C.eventCount)
    (he : ¬ A (G.endpoint (C.edge e) (C.direction e))) : C.payloadRow e i = 0 := by
  classical
  have aux : ∀ n, ∀ e : Fin C.eventCount, (C.time e).val = n →
      ¬ A (G.endpoint (C.edge e) (C.direction e)) → C.payloadRow e i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e ht he
      have hs : C.sourceCoeff e i = 0 := by
        by_contra hn
        exact he (C.source_local e i hn ▸ hi)
      have hp : ∀ p, C.predecessorCoeff e p * C.payloadRow p i = 0 := by
        intro p
        by_cases hz : C.predecessorCoeff e p = 0
        · simp [hz]
        · obtain ⟨hl, hp⟩ := C.predecessor_local e p hz
          have hnp : ¬ A (G.endpoint (C.edge p) (C.direction p)) := by
            intro hap
            apply he
            rw [← hl]
            exact endpoint_allowed A closed _ _ _ hap
          rw [ih (C.time p).val (by omega) p rfl hnp, mul_zero]
      have hh := congrFun (C.payload_row_equation e) i
      simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hs, hp] using hh
  exact aux _ e rfl he

include C closed in
/-- Exact decoding forces each selected sink to remain in the source's closed set. -/
theorem source_sink_inside (i : I) (hi : A (source i)) : A (sink i) := by
  classical
  by_contra hn
  have hs : C.decoderSourceCoeff i i = 0 := by
    by_contra hz
    exact hn (C.decoder_source_local i i hz ▸ hi)
  have hp : ∀ e, C.decoderEventCoeff i e * C.payloadRow e i = 0 := by
    intro e
    by_cases hz : C.decoderEventCoeff i e = 0
    · simp [hz]
    · have he : ¬ A (G.endpoint (C.edge e) (C.direction e)) := by
        intro ha
        apply hn
        rw [← C.decoder_event_local i e hz]
        exact endpoint_allowed A closed _ _ _ ha
      rw [payload_zero_outside C A closed i hi e he, mul_zero]
  have hh := congrFun (C.exact_decoder_row i) i
  have bad : (0 : ℤ) = 1 := by
    simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      IntegralForm.basis, hs, hp] using hh
  exact Int.zero_ne_one bad

include C in
theorem source_sink_reachable (i : I) :
    (G.deleted (∅ : Set E)).Reachable (source i) (sink i) :=
  source_sink_inside C (component G (source i)) (component_closed G (source i)) i
    (SimpleGraph.Reachable.refl _)

end Connectivity

section Restriction
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)
  (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))

abbrev SelectedEvent := {e : Fin C.eventCount // A (G.endpoint (C.edge e) (C.direction e))}
noncomputable def rowRestriction : IntegralForm.Row I →ₗ[ℤ]
    IntegralForm.Row (Input (source := source) A) :=
  LinearMap.pi fun i => LinearMap.proj i.val

@[simp] theorem rowRestriction_apply (r : IntegralForm.Row I) (i : Input (source := source) A) :
    rowRestriction A r i = r i.val := rfl

theorem rowRestriction_basis (i : I) (hi : A (source i)) :
    rowRestriction A (IntegralForm.basis i) =
      IntegralForm.basis (⟨i,hi⟩ : Input (source := source) A) := by
  ext j
  simp [rowRestriction, IntegralForm.basis, Subtype.ext_iff]

noncomputable def eventAt : Fin (Fintype.card (SelectedEvent C A)) ≃ SelectedEvent C A :=
  (Fintype.equivFin _).symm
noncomputable def eventIndex (e : SelectedEvent C A) : Fin (Fintype.card (SelectedEvent C A)) :=
  (eventAt C A).symm e
@[simp] theorem eventAt_index (e : SelectedEvent C A) :
    eventAt C A (eventIndex C A e) = e := Equiv.apply_symm_apply _ _

noncomputable def eventTime (p : Fin (Fintype.card (SelectedEvent C A))) : Fin T := C.time (eventAt C A p).val
noncomputable def eventDirection (p : Fin (Fintype.card (SelectedEvent C A))) : Bool := C.direction (eventAt C A p).val
noncomputable def eventEdge (p : Fin (Fintype.card (SelectedEvent C A))) : Edge (G := G) A :=
  ⟨C.edge (eventAt C A p).val, endpoint_allowed A closed _ _ false (eventAt C A p).property⟩
noncomputable def eventPayload (p : Fin (Fintype.card (SelectedEvent C A))) :
    IntegralForm.Row (Input (source := source) A) := rowRestriction A (C.payloadRow (eventAt C A p).val)

noncomputable def Known (v : Vertex A) (t : ℕ) :
    Submodule ℤ (IntegralForm.Row (Input (source := source) A)) :=
  IntegralKnowledge.known (restrictedSource A)
    (fun p => (graph A closed).endpoint (eventEdge C A closed p) (!(eventDirection C A p)))
    (fun p => (eventTime C A p).val) (eventPayload C A) v t

theorem source_known (v : Vertex A) (t : ℕ) (i : I) (hi : A (source i))
    (he : source i = v.val) : rowRestriction A (IntegralForm.basis i) ∈ Known C A closed v t := by
  rw [rowRestriction_basis A i hi]
  have hv : restrictedSource A ⟨i,hi⟩ = v := Subtype.ext he
  rw [← hv]
  exact IntegralKnowledge.source_known (restrictedSource A)
    (fun p => (graph A closed).endpoint (eventEdge C A closed p) (!(eventDirection C A p)))
    (fun p => (eventTime C A p).val) (eventPayload C A) ⟨i,hi⟩ t

theorem received_known (v : Vertex A) (t : ℕ) (e : SelectedEvent C A)
    (he : G.endpoint (C.edge e.val) (!(C.direction e.val)) = v.val)
    (ht : (C.time e.val).val < t) :
    rowRestriction A (C.payloadRow e.val) ∈ Known C A closed v t := by
  have hh := IntegralKnowledge.received_known (restrictedSource A)
    (fun p => (graph A closed).endpoint (eventEdge C A closed p) (!(eventDirection C A p)))
    (fun p => (eventTime C A p).val) (eventPayload C A) (eventIndex C A e)
    (by simpa [eventTime] using ht)
  have hv : (graph A closed).endpoint (eventEdge C A closed (eventIndex C A e))
      (!(eventDirection C A (eventIndex C A e))) = v := by
    apply Subtype.ext
    simpa [graph, eventEdge, eventDirection] using he
  rw [hv] at hh
  simpa only [Known, eventPayload, eventAt_index] using hh

theorem send_known (p : Fin (Fintype.card (SelectedEvent C A))) :
    eventPayload C A p ∈ Known C A closed
      ((graph A closed).endpoint (eventEdge C A closed p) (eventDirection C A p)) (eventTime C A p).val := by
  apply C.substituted_payload_mem (rowRestriction A)
  · intro i hi
    have he := C.source_local (eventAt C A p).val i hi
    have ha : A (source i) := he.symm ▸ (eventAt C A p).property
    exact source_known C A closed _ _ i ha he
  · intro e he
    have hl := C.predecessor_local (eventAt C A p).val e he
    have har : A (G.endpoint (C.edge e) (!(C.direction e))) := hl.1.symm ▸ (eventAt C A p).property
    have has : A (G.endpoint (C.edge e) (C.direction e)) := endpoint_allowed A closed _ _ _ har
    exact received_known C A closed _ _ ⟨e,has⟩ hl.1 hl.2

theorem decode_known (inside : ∀ i, A (source i) → A (sink i)) (i : Input (source := source) A) :
    IntegralForm.basis i ∈ Known C A closed (restrictedSink A inside i) T := by
  rw [← rowRestriction_basis A i.val i.property]
  apply C.substituted_decoder_mem (rowRestriction A)
  · intro j hj
    have he := C.decoder_source_local i.val j hj
    have ha : A (source j) := he.symm ▸ inside i.val i.property
    exact source_known C A closed _ _ j ha he
  · intro e he
    have hl := C.decoder_event_local i.val e he
    have har : A (G.endpoint (C.edge e) (!(C.direction e))) := hl.symm ▸ inside i.val i.property
    have has : A (G.endpoint (C.edge e) (C.direction e)) := endpoint_allowed A closed _ _ _ har
    exact received_known C A closed _ _ ⟨e,has⟩ hl (C.time e).isLt

theorem event_budget : Function.Injective
    (fun p => (eventTime C A p, eventEdge C A closed p)) := by
  intro p q h
  apply (eventAt C A).injective
  apply Subtype.ext
  apply C.shared
  have ht : eventTime C A p = eventTime C A q := congrArg Prod.fst h
  have he : (eventEdge C A closed p).val = (eventEdge C A closed q).val :=
    congrArg (fun z => z.2.val) h
  exact Prod.ext ht he

noncomputable def restrict (inside : ∀ i, A (source i) → A (sink i)) :
    CausalIntegralCode (graph A closed) (restrictedSource A) (restrictedSink A inside) T :=
  CausalIntegralCode.ofLocalKnowledge (graph A closed) (restrictedSource A) (restrictedSink A inside)
    T (Fintype.card (SelectedEvent C A)) (eventTime C A) (eventEdge C A closed) (eventDirection C A)
    (eventPayload C A) (event_budget C A closed) (send_known C A closed) (decode_known C A closed inside)

theorem restrict_edge_bijective (inside : ∀ i, A (source i) → A (sink i))
    (hedge : Function.Bijective C.edge) : Function.Bijective (restrict C A closed inside).edge := by
  constructor
  · intro p q h
    apply (eventAt C A).injective
    apply Subtype.ext
    apply hedge.1
    exact congrArg Subtype.val h
  · intro e
    obtain ⟨p,hp⟩ := hedge.2 e.val
    have ha : A (G.endpoint (C.edge p) (C.direction p)) := by
      rw [hp]
      exact endpoint_allowed A closed _ false _ e.property
    refine ⟨eventIndex C A ⟨p,ha⟩, ?_⟩
    apply Subtype.ext
    simpa [restrict, CausalIntegralCode.ofLocalKnowledge, eventEdge] using hp

theorem restrict_direction (inside : ∀ i, A (source i) → A (sink i))
    (hd : ∀ e, C.direction e = false) : ∀ e, (restrict C A closed inside).direction e = false := by
  intro e
  exact hd _

end Restriction
#print axioms source_sink_reachable
#print axioms restrict
#print axioms restrict_edge_bijective
end LiLi.Generalizations.Code.IntegralComponentCode
