import Generalizations.BGS.AmplificationTheorem

/-! Checked normalization of an arbitrary concrete finite scalar graph into ScalarInstance. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

open LiLi.InputFamily LiLi.Generalizations.Code

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq I]

noncomputable def ofGraph (G : EdgeGraph V E) (source sink : I → V)
    (hterminal : Function.Injective (fun p : I × Bool => if p.2 then sink p.1 else source p.1))
    (hI : 0 < Fintype.card I) (b T : ℕ) (hb : 0 < b) (hT : 0 < T)
    (hconn : (G.deleted ∅).Connected) (hsimple : NoParallelEdges G)
    (hdegree : ∀ v, incidenceDegree G v ≤ 3)
    (hleaf : ∀ p : I × Bool, incidenceDegree G (if p.2 then sink p.1 else source p.1) = 1)
    (hprivate : ∀ e, ∃ a, G.endpoint e a ∉ Set.range
      (fun p : I × Bool => if p.2 then sink p.1 else source p.1))
    (hdist : G.OwnPairDistanceAtLeast ∅ source sink b)
    (code : CausalIntegralCode G source sink T)
    (hedge : Function.Bijective code.edge) (hdir : ∀ e, code.direction e = false) : ScalarInstance := by
  classical
  let terminal : I × Bool → V := fun p => if p.2 then sink p.1 else source p.1
  let i : I := Classical.choice (Fintype.card_pos_iff.mp hI)
  have hE : 0 < Fintype.card E := by
    have hcard : Nat.card (IncidentPort G (source i)) = 1 := hleaf (i,false)
    obtain ⟨_,⟨p⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
    exact Fintype.card_pos_iff.mpr ⟨p.val.1⟩
  let G' := canonicalGraph terminal hterminal G
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let C := canonicalCode terminal hterminal code
  exact {
    k := Fintype.card I
    m := Fintype.card E
    b := b
    T := T
    k_pos := hI
    m_pos := hE
    b_pos := hb
    T_pos := hT
    W := Nonterminal terminal
    fintypeW := inferInstance
    graph := edgeRelabelGraph G' σ
    connected := edgeRelabel_connected G' σ (canonical_connected terminal hterminal G hconn)
    simple := edgeRelabel_simple G' σ (canonical_simple terminal hterminal G hsimple)
    degree := fun v => by
      rw [edgeRelabel_degree,canonical_degree]
      exact hdegree _
    leaf := fun p => by
      rw [edgeRelabel_degree,canonical_degree]
      exact hleaf ((Fintype.equivFin I).symm p.1,p.2)
    privateEnd := fun e => canonical_private_endpoint terminal hterminal G hprivate (σ e)
    distance := edgeRelabel_distance G' σ _ _ b (canonical_distance terminal hterminal G b hdist)
    code := edgeRelabelCode G' σ C
    edge_bijective := edgeRelabelCode_bijective G' σ C
      (canonicalCode_edge_bijective terminal hterminal code hedge)
    direction_false := edgeRelabelCode_direction G' σ C
      (canonicalCode_direction_false terminal hterminal code hdir) }

section Metadata
variable (G : EdgeGraph V E) (source sink : I → V)
    (hterminal : Function.Injective (fun p : I × Bool => if p.2 then sink p.1 else source p.1))
    (hI : 0 < Fintype.card I) (b T : ℕ) (hb : 0 < b) (hT : 0 < T)
    (hconn : (G.deleted ∅).Connected) (hsimple : NoParallelEdges G)
    (hdegree : ∀ v, incidenceDegree G v ≤ 3)
    (hleaf : ∀ p : I × Bool, incidenceDegree G (if p.2 then sink p.1 else source p.1) = 1)
    (hprivate : ∀ e, ∃ a, G.endpoint e a ∉ Set.range
      (fun p : I × Bool => if p.2 then sink p.1 else source p.1))
    (hdist : G.OwnPairDistanceAtLeast ∅ source sink b)
    (code : CausalIntegralCode G source sink T)
    (hedge : Function.Bijective code.edge) (hdir : ∀ e, code.direction e = false)

@[simp] theorem ofGraph_k :
    (ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).k =
      Fintype.card I := rfl
@[simp] theorem ofGraph_m :
    (ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).m =
      Fintype.card E := rfl
@[simp] theorem ofGraph_b :
    (ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).b = b := rfl
@[simp] theorem ofGraph_T :
    (ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).T = T := rfl
@[simp] theorem ofGraph_ceiling :
    (ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).ceiling =
      (Fintype.card E : ℝ)/((Fintype.card I : ℝ)*b) := rfl

noncomputable def ofGraphIso :
    ((ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).graph.deleted ∅) ≃g
      G.deleted ∅ := by
  let terminal : I × Bool → V := fun p => if p.2 then sink p.1 else source p.1
  exact (edgeRelabelIso (canonicalGraph terminal hterminal G) (Fintype.equivFin E).symm).trans
    (LiLi.InputNormalization.deletedIso G (canonicalVertexEquiv terminal hterminal) ∅)

@[simp] theorem ofGraph_vertexCount :
    (ofGraph G source sink hterminal hI b T hb hT hconn hsimple hdegree hleaf hprivate hdist code hedge hdir).vertexCount =
      Fintype.card V :=
  Fintype.card_congr (ofGraphIso G source sink hterminal hI b T hb hT hconn hsimple
    hdegree hleaf hprivate hdist code hedge hdir).toEquiv

end Metadata

#print axioms ofGraph
#print axioms ofGraph_ceiling

end LiLi.Generalizations.BGS.ScalarInstance
