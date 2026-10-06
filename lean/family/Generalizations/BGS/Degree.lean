import Generalizations.BGS.TensorGraph

/-!
# Physical incidence degree in the one-way tensor

Incident ports retain the physical edge and its endpoint.  Since all graphs
are loopless, this is the usual number of incident physical edges.  The
degree bound is proved from actual endpoint maps, not supplied as a tensor
certificate.  Boundary leaf ports are the precise degree-one input data.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

abbrev IncidentPort {V E : Type*} (G : EdgeGraph V E) (v : V) :=
  {p : E × Bool // G.endpoint p.1 p.2 = v}

noncomputable def incidenceDegree {V E : Type*} [Fintype E]
    (G : EdgeGraph V E) (v : V) : ℕ := Nat.card (IncidentPort G v)

structure BoundaryLeafPorts {k : ℕ} {W E : Type*}
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) where
  port : Fin k × Bool → E × Bool
  endpoint : ∀ t, inner.endpoint (port t).1 (port t).2 = Sum.inl t
  unique : ∀ t e b, inner.endpoint e b = Sum.inl t → (e,b) = port t

theorem BoundaryLeafPorts.port_injective {k : ℕ} {W E : Type*}
    {inner : EdgeGraph ((Fin k × Bool) ⊕ W) E} (L : BoundaryLeafPorts inner) :
    Function.Injective L.port := by
  intro t u h
  have hh := congrArg (fun p : E × Bool => inner.endpoint p.1 p.2) h
  simpa only [L.endpoint,Sum.inl.injEq] using hh

variable {d k : ℕ} (C : ColoredCover d k) {V W E : Type*}
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)

def outerIncidentLift (L : BoundaryLeafPorts inner) (l : Fin C.nLeft) (v : V)
    (p : IncidentPort outer v) :
    IncidentPort (tensorGraph C outer inner) (Sum.inl (l,v)) := by
  let rj := C.edgeEquiv (l,p.val.1)
  let eb := L.port (rj.2,p.val.2)
  refine ⟨((rj.1,eb.1),eb.2),?_⟩
  change innerEmbedding C outer.endpoint rj.1 (inner.endpoint eb.1 eb.2) = Sum.inl (l,v)
  rw [L.endpoint]
  simpa [rj,innerEmbedding,C.first_color] using p.property

theorem outerIncidentLift_surjective (L : BoundaryLeafPorts inner)
    (l : Fin C.nLeft) (v : V) :
    Function.Surjective (outerIncidentLift C outer inner L l v) := by
  rintro ⟨⟨⟨r,e⟩,s⟩,h⟩
  cases he : inner.endpoint e s with
  | inr w => simp [tensorGraph,innerEmbedding,he] at h
  | inl t =>
    have hp : (C.edgeEquiv.symm (r,t.1)).1 = l ∧
        outer.endpoint (C.rightType r) t.2 = v := by
      simpa only [tensorGraph,he,innerEmbedding,Sum.inl.injEq,Prod.mk.injEq] using h
    let p : IncidentPort outer v := ⟨(C.rightType r,t.2),hp.2⟩
    have hedge : C.edgeEquiv (l,C.rightType r) = (r,t.1) := by
      have harg : (l,C.rightType r) = C.edgeEquiv.symm (r,t.1) := by
        apply Prod.ext
        · exact hp.1.symm
        · exact (inverse_first_color C r t.1).symm
      rw [harg]
      simp
    have hport : (e,s) = L.port t := L.unique t e s he
    refine ⟨p,Subtype.ext ?_⟩
    simp [outerIncidentLift,p,hedge,← hport]

theorem outerIncidentLift_injective (L : BoundaryLeafPorts inner)
    (l : Fin C.nLeft) (v : V) :
    Function.Injective (outerIncidentLift C outer inner L l v) := by
  intro p q h
  have hv := congrArg Subtype.val h
  have hr := congrArg (fun z : (TensorEdge C E) × Bool => z.1.1) hv
  change (C.edgeEquiv (l,p.val.1)).1 = (C.edgeEquiv (l,q.val.1)).1 at hr
  have he := C.different_arcs_different_right l hr
  have hl := congrArg (fun z : (TensorEdge C E) × Bool => (z.1.2,z.2)) hv
  change L.port ((C.edgeEquiv (l,p.val.1)).2,p.val.2) =
    L.port ((C.edgeEquiv (l,q.val.1)).2,q.val.2) at hl
  have hb := congrArg Prod.snd (L.port_injective hl)
  exact Subtype.ext (Prod.ext he hb)

theorem tensor_outer_degree_eq [Fintype E]
    (L : BoundaryLeafPorts inner) (l : Fin C.nLeft) (v : V) :
    incidenceDegree (tensorGraph C outer inner) (Sum.inl (l,v)) = incidenceDegree outer v := by
  classical
  let e := Equiv.ofBijective (outerIncidentLift C outer inner L l v)
    ⟨outerIncidentLift_injective C outer inner L l v,
      outerIncidentLift_surjective C outer inner L l v⟩
  simpa [incidenceDegree,Nat.card_eq_fintype_card] using (Fintype.card_congr e).symm

/-- In particular every old degree-one terminal remains degree one. -/
theorem tensor_outer_leaf [Fintype E] (L : BoundaryLeafPorts inner)
    (l : Fin C.nLeft) (v : V) (hv : incidenceDegree outer v = 1) :
    incidenceDegree (tensorGraph C outer inner) (Sum.inl (l,v)) = 1 := by
  rw [tensor_outer_degree_eq C outer inner L l v,hv]

theorem tensor_outer_degree_le [Fintype E]
    (L : BoundaryLeafPorts inner) (l : Fin C.nLeft) (v : V) :
    incidenceDegree (tensorGraph C outer inner) (Sum.inl (l,v)) ≤ incidenceDegree outer v := by
  classical
  have h := Fintype.card_le_of_surjective _ (outerIncidentLift_surjective C outer inner L l v)
  simpa [incidenceDegree,Nat.card_eq_fintype_card] using h

def internalIncidentLift (r : Fin C.nRight) (w : W)
    (p : IncidentPort inner (Sum.inr w)) :
    IncidentPort (tensorGraph C outer inner) (Sum.inr (r,w)) :=
  ⟨((r,p.val.1),p.val.2),by
    change innerEmbedding C outer.endpoint r (inner.endpoint p.val.1 p.val.2) = Sum.inr (r,w)
    rw [p.property]
    rfl⟩

theorem internalIncidentLift_surjective (r : Fin C.nRight) (w : W) :
    Function.Surjective (internalIncidentLift C outer inner r w) := by
  rintro ⟨⟨⟨s,e⟩,b⟩,h⟩
  cases he : inner.endpoint e b with
  | inl t => simp [tensorGraph,innerEmbedding,he] at h
  | inr z =>
    have hh : s = r ∧ z = w := by
      simpa only [tensorGraph,he,innerEmbedding,Sum.inr.injEq,Prod.mk.injEq] using h
    rcases hh with ⟨rfl,rfl⟩
    exact ⟨⟨(e,b),he⟩,rfl⟩

theorem tensor_internal_degree_le [Fintype E] (r : Fin C.nRight) (w : W) :
    incidenceDegree (tensorGraph C outer inner) (Sum.inr (r,w)) ≤
      incidenceDegree inner (Sum.inr w) := by
  classical
  have h := Fintype.card_le_of_surjective _ (internalIncidentLift_surjective C outer inner r w)
  simpa [incidenceDegree,Nat.card_eq_fintype_card] using h

/-- Maximum physical degree is preserved by leaf-boundary tensoring. -/
theorem tensor_degree_bound [Fintype E] (L : BoundaryLeafPorts inner) (D : ℕ)
    (houter : ∀ v, incidenceDegree outer v ≤ D)
    (hinner : ∀ w, incidenceDegree inner (Sum.inr w) ≤ D) :
    ∀ v, incidenceDegree (tensorGraph C outer inner) v ≤ D := by
  rintro (⟨l,v⟩ | ⟨r,w⟩)
  · exact (tensor_outer_degree_le C outer inner L l v).trans (houter v)
  · exact (tensor_internal_degree_le C outer inner r w).trans (hinner w)

#print axioms tensor_degree_bound
#print axioms tensor_outer_leaf

end LiLi.Generalizations.BGS
