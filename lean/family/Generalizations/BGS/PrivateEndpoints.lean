import Generalizations.BGS.EdgeRelabel

/-! Concrete preservation and counting consequences of private nonterminal endpoints. -/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

variable {k : ℕ} {W E : Type*}
    (G : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (privateEnd : ∀ e, ∃ b w, G.endpoint e b = Sum.inr w)

include privateEnd in
theorem terminal_endpoint_direction_unique (e : E) (b c : Bool)
    (t s : Fin k × Bool) (hb : G.endpoint e b = Sum.inl t)
    (hc : G.endpoint e c = Sum.inl s) : b = c := by
  obtain ⟨a,w,ha⟩ := privateEnd e
  cases b <;> cases c <;> cases a <;> simp_all

include privateEnd in
theorem BoundaryLeafPorts.edge_injective (L : BoundaryLeafPorts G) :
    Function.Injective (fun t => (L.port t).1) := by
  intro t s he
  change (L.port t).1 = (L.port s).1 at he
  have hc : G.endpoint (L.port t).1 (L.port s).2 = Sum.inl s := by rw [he]; exact L.endpoint s
  have hd := terminal_endpoint_direction_unique G privateEnd (L.port t).1
    (L.port t).2 (L.port s).2 t s (L.endpoint t) hc
  exact L.port_injective (Prod.ext he hd)

include privateEnd in
theorem BoundaryLeafPorts.terminals_le_edges [Fintype E] (L : BoundaryLeafPorts G) :
    2*k ≤ Fintype.card E := by
  have hh := Fintype.card_le_of_injective _ (L.edge_injective G privateEnd)
  simpa [Nat.mul_comm] using hh

noncomputable def BoundaryLeafPorts.ofDegreeOne [Fintype E]
    (h : ∀ t, incidenceDegree G (Sum.inl t) = 1) : BoundaryLeafPorts G := by
  classical
  have hex (t : Fin k × Bool) := Nat.card_eq_one_iff_exists.mp (h t)
  choose port unique using hex
  exact {
    port := fun t => (port t).val
    endpoint := fun t => (port t).property
    unique := fun t e b hb => congrArg Subtype.val (unique t ⟨(e,b),hb⟩) }

/-- The canonical complement really contains the old private endpoints. -/
theorem canonical_private_endpoint {V E I : Type*} [Fintype I] [DecidableEq I]
    (terminal : I × Bool → V) (hinj : Function.Injective terminal)
    (G : EdgeGraph V E)
    (h : ∀ e, ∃ b, G.endpoint e b ∉ Set.range terminal) :
    ∀ e, ∃ b w, (canonicalGraph terminal hinj G).endpoint e b = Sum.inr w := by
  intro e
  obtain ⟨b,hb⟩ := h e
  cases he : (canonicalGraph terminal hinj G).endpoint e b with
  | inr w => exact ⟨b,w,he⟩
  | inl p =>
    have hh := congrArg (canonicalVertexEquiv terminal hinj) he
    have hval : G.endpoint e b = terminal ((Fintype.equivFin I).symm p.1,p.2) := by
      simpa only [canonicalGraph,LiLi.InputNormalization.relabelGraph,
        Equiv.apply_symm_apply,canonicalVertexEquiv_terminal,terminalCoordinates] using hh
    exact (hb ⟨((Fintype.equivFin I).symm p.1,p.2),hval.symm⟩).elim

#print axioms BoundaryLeafPorts.terminals_le_edges
#print axioms canonical_private_endpoint

end LiLi.Generalizations.BGS
