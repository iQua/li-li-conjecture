import Generalizations.Code.IntegralSharedRelabel
import Generalizations.BGS.Degree
import InputNormalization

/-! Explicit canonical boundary coordinates for arbitrary distinct-terminal instances. -/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily LiLi.Generalizations.Code

variable {V E I : Type*} [Fintype I] [DecidableEq I]
    (terminal : I × Bool → V) (hinj : Function.Injective terminal)

noncomputable def terminalCoordinates (p : Fin (Fintype.card I) × Bool) : V :=
  terminal ((Fintype.equivFin I).symm p.1,p.2)

include hinj in
theorem terminalCoordinates_injective : Function.Injective (terminalCoordinates terminal) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := hinj h
  exact Prod.ext ((Fintype.equivFin I).symm.injective (congrArg Prod.fst he))
    (congrArg (fun z : I × Bool => z.2) he)

abbrev Nonterminal := {v : V // v ∉ Set.range (terminalCoordinates terminal)}
abbrev CanonicalVertex := (Fin (Fintype.card I) × Bool) ⊕ Nonterminal terminal

noncomputable def canonicalVertexEquiv : CanonicalVertex terminal ≃ V := by
  classical
  exact (Equiv.sumCongr
    (Equiv.ofInjective (terminalCoordinates terminal) (terminalCoordinates_injective terminal hinj))
    (Equiv.refl (Nonterminal terminal))).trans
      (Equiv.Set.sumCompl (Set.range (terminalCoordinates terminal)))

@[simp] theorem canonicalVertexEquiv_terminal (p : Fin (Fintype.card I) × Bool) :
    canonicalVertexEquiv terminal hinj (Sum.inl p) = terminalCoordinates terminal p := rfl

@[simp] theorem canonicalVertexEquiv_symm_terminal (p : Fin (Fintype.card I) × Bool) :
    (canonicalVertexEquiv terminal hinj).symm (terminalCoordinates terminal p) = Sum.inl p :=
  (canonicalVertexEquiv terminal hinj).symm_apply_apply (Sum.inl p)

noncomputable def canonicalGraph (G : EdgeGraph V E) : EdgeGraph (CanonicalVertex terminal) E :=
  LiLi.InputNormalization.relabelGraph G (canonicalVertexEquiv terminal hinj)

noncomputable def canonicalCode {G : EdgeGraph V E} {T : ℕ}
    (C : CausalIntegralCode G (fun i => terminal (i,false)) (fun i => terminal (i,true)) T) :
    CausalIntegralCode (canonicalGraph terminal hinj G)
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) T := by
  classical
  let D := C.reindexSessions (Fintype.equivFin I).symm
  let D' := D.mapVertices (canonicalGraph terminal hinj G)
    (canonicalVertexEquiv terminal hinj).symm (by intro e b; rfl)
  exact D'.withTerminals (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true))
    (by intro i; exact canonicalVertexEquiv_symm_terminal terminal hinj (i,false))
    (by intro i; exact canonicalVertexEquiv_symm_terminal terminal hinj (i,true))

theorem canonicalCode_edge_bijective {G : EdgeGraph V E} {T : ℕ}
    (C : CausalIntegralCode G (fun i => terminal (i,false)) (fun i => terminal (i,true)) T)
    (h : Function.Bijective C.edge) : Function.Bijective (canonicalCode terminal hinj C).edge := h

theorem canonicalCode_direction_false {G : EdgeGraph V E} {T : ℕ}
    (C : CausalIntegralCode G (fun i => terminal (i,false)) (fun i => terminal (i,true)) T)
    (h : ∀ e, C.direction e = false) : ∀ e, (canonicalCode terminal hinj C).direction e = false := h

theorem canonical_connected (G : EdgeGraph V E) (h : (G.deleted ∅).Connected) :
    ((canonicalGraph terminal hinj G).deleted ∅).Connected :=
  (LiLi.InputNormalization.deletedIso G (canonicalVertexEquiv terminal hinj) ∅).connected_iff.mpr h

theorem canonical_distance (G : EdgeGraph V E) (b : ℕ)
    (h : G.OwnPairDistanceAtLeast ∅ (fun i => terminal (i,false)) (fun i => terminal (i,true)) b) :
    (canonicalGraph terminal hinj G).OwnPairDistanceAtLeast ∅
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) b := by
  intro i p
  let e := LiLi.InputNormalization.deletedIso G (canonicalVertexEquiv terminal hinj) ∅
  have hh := h ((Fintype.equivFin I).symm i) (p.map e.toHom)
  exact hh.trans_eq (SimpleGraph.Walk.length_map e.toHom p)

/-- Physical incidences are transported bijectively, not just numerically bounded. -/
noncomputable def canonicalIncidentEquiv (G : EdgeGraph V E) (v : CanonicalVertex terminal) :
    IncidentPort (canonicalGraph terminal hinj G) v ≃
      IncidentPort G (canonicalVertexEquiv terminal hinj v) where
  toFun p := ⟨p.val,by
    have h := congrArg (canonicalVertexEquiv terminal hinj) p.property
    simpa [canonicalGraph,LiLi.InputNormalization.relabelGraph] using h⟩
  invFun p := ⟨p.val,by
    have h := congrArg (canonicalVertexEquiv terminal hinj).symm p.property
    simpa [canonicalGraph,LiLi.InputNormalization.relabelGraph] using h⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem canonical_degree [Fintype E] (G : EdgeGraph V E) (v : CanonicalVertex terminal) :
    incidenceDegree (canonicalGraph terminal hinj G) v =
      incidenceDegree G (canonicalVertexEquiv terminal hinj v) :=
  Nat.card_congr (canonicalIncidentEquiv terminal hinj G v)

theorem canonical_simple (G : EdgeGraph V E) (h : NoParallelEdges G) :
    NoParallelEdges (canonicalGraph terminal hinj G) := by
  intro e f hef
  apply h e f
  rcases hef with hef | hef
  · left
    exact ⟨by simpa [canonicalGraph,LiLi.InputNormalization.relabelGraph] using
      congrArg (canonicalVertexEquiv terminal hinj) hef.1,
      by simpa [canonicalGraph,LiLi.InputNormalization.relabelGraph] using
        congrArg (canonicalVertexEquiv terminal hinj) hef.2⟩
  · right
    exact ⟨by simpa [canonicalGraph,LiLi.InputNormalization.relabelGraph] using
      congrArg (canonicalVertexEquiv terminal hinj) hef.1,
      by simpa [canonicalGraph,LiLi.InputNormalization.relabelGraph] using
        congrArg (canonicalVertexEquiv terminal hinj) hef.2⟩

/-- Degree-one boundary statements supply the actual unique incident ports
required by the tensor, without a separate structural assumption. -/
noncomputable def canonicalLeafPorts [Fintype E] (G : EdgeGraph V E)
    (h : ∀ t, incidenceDegree G (terminal t) = 1) :
    BoundaryLeafPorts (canonicalGraph terminal hinj G) := by
  classical
  have hc (p : Fin (Fintype.card I) × Bool) :
      Nat.card (IncidentPort (canonicalGraph terminal hinj G) (Sum.inl p)) = 1 := by
    change incidenceDegree (canonicalGraph terminal hinj G) (Sum.inl p) = 1
    rw [canonical_degree]
    exact h ((Fintype.equivFin I).symm p.1,p.2)
  have hex (p : Fin (Fintype.card I) × Bool) := Nat.card_eq_one_iff_exists.mp (hc p)
  choose port unique using hex
  exact {
    port := fun p => (port p).val
    endpoint := fun p => (port p).property
    unique := fun p e b hb => congrArg Subtype.val (unique p ⟨(e,b),hb⟩) }

#print axioms canonicalCode
#print axioms canonical_distance
#print axioms canonical_degree
#print axioms canonicalLeafPorts

end LiLi.Generalizations.BGS
