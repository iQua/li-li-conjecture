import Generalizations.Code.IntegralComponentCode
import Generalizations.BGS.Degree

/-! Exact physical degree and explicit leaf-edge transport on closed components. -/
namespace LiLi.Generalizations.Code.IntegralComponentCode
open LiLi.InputFamily LiLi.ComponentCode LiLi.Generalizations.BGS

variable {V E I : Type*} {G : EdgeGraph V E}
  (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))

noncomputable def incidentPortEquiv (v : Vertex A) :
    IncidentPort (graph A closed) v ≃ IncidentPort G v.val where
  toFun p := ⟨(p.val.1.val,p.val.2),congrArg Subtype.val p.property⟩
  invFun p := ⟨(⟨p.val.1, endpoint_allowed A closed p.val.1 p.val.2 false
    (p.property.symm ▸ v.property)⟩,p.val.2),Subtype.ext p.property⟩
  left_inv p := by rfl
  right_inv p := by rfl

/-- Every incidence at a retained vertex is retained, so degree is equal. -/
theorem restricted_degree [Fintype E] (v : Vertex A) :
    incidenceDegree (graph A closed) v = incidenceDegree G v.val := by
  classical
  exact Nat.card_congr (incidentPortEquiv A closed v)

variable {source : I → V}
  (leaf : I → E) (side : I → Bool)
  (leaf_endpoint : ∀ i, G.endpoint (leaf i) (side i) = source i)

noncomputable def restrictedLeafEdge (i : Input (source := source) A) : Edge (G := G) A :=
  ⟨leaf i.val, endpoint_allowed A closed _ (side i.val) false
    ((leaf_endpoint i.val).symm ▸ i.property)⟩

theorem restrictedLeafEdge_endpoint (i : Input (source := source) A) :
    (graph A closed).endpoint (restrictedLeafEdge A closed leaf side leaf_endpoint i)
      (side i.val) = restrictedSource A i :=
  Subtype.ext (leaf_endpoint i.val)

include leaf_endpoint in
theorem restrictedLeafEdge_injective (hl : Function.Injective leaf) :
    Function.Injective (restrictedLeafEdge A closed leaf side leaf_endpoint) := by
  intro i j h
  apply Subtype.ext
  exact hl (congrArg Subtype.val h)


/-- Restricting both endpoints of the selected sessions preserves joint
terminal injectivity, including source/sink separation. -/
theorem restricted_terminals_injective {source sink : I → V}
    (inside : ∀ i, A (source i) → A (sink i))
    (ht : Function.Injective (fun p : I × Bool => if p.2 then sink p.1 else source p.1)) :
    Function.Injective (fun p : Input (source := source) A × Bool =>
      if p.2 then restrictedSink A inside p.1 else restrictedSource A p.1) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hv := congrArg Subtype.val h
  have he : (i.val,b) = (j.val,c) := ht (by cases b <;> cases c <;> exact hv)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (congrArg (fun p : I × Bool => p.2) he)

#print axioms restricted_degree
#print axioms restrictedLeafEdge_injective
end LiLi.Generalizations.Code.IntegralComponentCode
