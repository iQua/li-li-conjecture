import Generalizations.BGS.TensorGraph
import InputFamilyTreeBridge

/-!
# Hop-distance multiplication for the one-way tensor

The proof specializes the existing proved HWZ tree-excursion machinery to one
oriented representative of each physical outer edge.  It does not assume a
BGS shortest-path conclusion, and it never restricts routing to directed or
time-respecting paths.  The supplied inner and outer distance hypotheses are
ordinary undirected hop-distance bounds for the input graphs.
-/

namespace LiLi.Generalizations.BGS

open SimpleGraph LiLi.InputFamily LiLi.InputFamilyDistance LiLi.InputFamilyRootExcursions

variable {d k : ℕ} (B : ColoredCover d k)
variable {V W E₂ : Type*}

theorem outer_endpoint_adj (outer : EdgeGraph V (Fin d)) (a : Fin d) (b : Bool) :
    (outer.deleted (∅ : Set (Fin d))).Adj (outer.endpoint a b) (outer.endpoint a (!b)) := by
  refine ⟨a, by simp, ?_⟩
  cases b <;> simp

theorem primitive_outer_adjacency_oneway
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (F₂ : Set E₂)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) {s t : V}
    (p : (expandedGraph B outer.endpoint inner F₂).Walk
      (Sum.inl (l,s)) (Sum.inl (l,t)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p)
    (hnil : ¬ p.Nil) (hroot : NoInternalRoot (fun v => Sum.inl (l,v)) p) :
    (outer.deleted (∅ : Set (Fin d))).Adj s t := by
  let arc := outer.endpoint
  have hst : s ≠ t := by
    intro h
    apply hnil
    apply hp.nil_iff_eq.mpr
    simp [h]
  obtain ⟨u,hfirst,tail,rfl⟩ := SimpleGraph.Walk.not_nil_iff.mp hnil
  cases u with
  | inl lv => exact False.elim (no_outer_outer_edge B arc inner F₂ (l,s) lv hfirst)
  | inr rx =>
    rcases rx with ⟨r,x⟩
    have htail : ¬ tail.Nil := by intro h; have hh := h.eq; cases hh
    have hlast := tail.adj_penultimate htail
    have hmTail := supportedMap_of_cons (incidenceVertex B) T hfirst tail hm
    have hmConcat : SupportedMap (incidenceVertex B) T (tail.dropLast.concat hlast) := by
      rw [SimpleGraph.Walk.concat_dropLast]
      exact hmTail
    have hmDrop : SupportedMap (incidenceVertex B) T tail.dropLast := by
      rw [SimpleGraph.Walk.concat_eq_append,supportedMap_append_iff] at hmConcat
      exact hmConcat.1
    have henter : T.Adj (Sum.inl l) (Sum.inr r) := by
      have hh := hm { fst := Sum.inl (l,s), snd := Sum.inr (r,x), adj := hfirst } (by simp)
      rcases hh with hh | hh
      · cases hh
      · exact hh
    have hlastSupported :
        T.Adj (Sum.inl l) (incidenceVertex B tail.penultimate) := by
      have hh := hmConcat { fst := tail.penultimate, snd := Sum.inl (l,t), adj := hlast }
        (by rw [SimpleGraph.Walk.darts_concat,List.concat_eq_append]; exact List.mem_concat_self)
      rcases hh with hh | hh
      · have hin : tail.penultimate ∈ tail.support.dropLast :=
          tail.penultimate_mem_dropLast_support htail
        have hn := hroot tail.penultimate (by simpa [NoInternalRoot] using hin)
        have hv := vertex_of_outer_copy B l tail.penultimate hh
        exact False.elim (hn hv)
      · exact hh.symm
    cases hv : tail.penultimate with
    | inl lv =>
      have he : (expandedGraph B arc inner F₂).Adj (Sum.inl lv) (Sum.inl (l,t)) := by
        simpa [hv] using hlast
      exact False.elim (no_outer_outer_edge B arc inner F₂ lv (l,t) he)
    | inr ry =>
      rcases ry with ⟨r',y⟩
      let middle := tail.dropLast.copy rfl hv
      have hmiddle : SupportedMap (incidenceVertex B) T middle := by
        simpa only [middle,SupportedMap,SimpleGraph.Walk.darts_copy] using hmDrop
      have havoid : ∀ z ∈ middle.support, incidenceVertex B z ≠ Sum.inl l := by
        intro z hz heq
        have hin : z ∈ tail.support.dropLast := by
          simpa only [middle,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_dropLast htail] using hz
        have hn := hroot z (by simpa [NoInternalRoot] using hin)
        exact hn (vertex_of_outer_copy B l z heq)
      have hleave : T.Adj (Sum.inl l) (Sum.inr r') := by simpa [hv,incidenceVertex] using hlastSupported
      have hrr := outer_excursion_same_inner B arc inner F₂ T hT l r r' x y
        henter hleave middle hmiddle havoid
      subst r'
      have hlast' : (expandedGraph B arc inner F₂).Adj (Sum.inr (r,y)) (Sum.inl (l,t)) := by
        simpa [hv] using hlast
      obtain ⟨j,b,hx,hy,hs,ht⟩ := matching_connectors_give_arc B arc l r s t hst x y
        (outer_inner_adj_connector B arc inner F₂ _ _ hfirst)
        (outer_inner_adj_connector B arc inner F₂ _ _ hlast'.symm)
      simpa [hs,ht,arc] using outer_endpoint_adj outer (B.rightType r) b


/-- Compress actual primitive root excursions into an actual outer deleted
walk, charging the inner-distance cost proved by the nested-excursion induction. -/
theorem forest_root_distance_oneway
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (F₂ : Set E₂) (b₁ b₂ : ℕ)
    (innerDistance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) (s t : V)
    (outerDistance : ∀ q : (outer.deleted (∅ : Set (Fin d))).Walk s t, b₁ ≤ q.length)
    (p : (expandedGraph B outer.endpoint inner F₂).Walk
      (Sum.inl (l,s)) (Sum.inl (l,t)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p) :
    b₁ * b₂ ≤ weightedLength (physicalWeight B) p := by
  apply root_distance_multiplication (outer.deleted (∅ : Set (Fin d))) (fun v => Sum.inl (l,v))
    (by intro a b h; exact (Prod.mk.inj (Sum.inl.inj h)).2)
    (physicalWeight B) (incidenceVertex B) T b₁ b₂ _ p hp hm outerDistance
  intro a b q hq hqm hqn hqr
  have hadj := primitive_outer_adjacency_oneway B outer inner F₂ T hT l q hq hqm hqn hqr
  refine ⟨hadj,?_⟩
  exact forest_outer_path_lower B outer.endpoint
    outer.loopless inner F₂ b₂ innerDistance T hT
    l a b hadj.ne q hq hqm

/-- Actual deleted own-pair distance multiplication on the concrete physical
product. Short arbitrary undirected walks first produce an expanded simple
path and an acyclic incidence support; the proved forest argument rules them
out. There is no assumed product-distance or excursion-cost contract here. -/
theorem physicalProduct_distance_oneway {F I : Type*} [Fintype F] [Fintype E₂]
    (outer : EdgeGraph V (Fin d))
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (F₂ : Set E₂)
    (A b₁ b₂ : ℕ) (source sink : I → V)
    (outerDistance : outer.OwnPairDistanceAtLeast (∅ : Set (Fin d)) source sink b₁)
    (innerDistance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (girth : B.GirthAtLeast (2 * (b₁ * b₂))) :
    (physicalProduct B outer.endpoint
      outer.loopless cutEndpoint hcut inner A).OwnPairDistanceAtLeast
      (↑(physicalCut (F := F) B F₂ A))
      (fun li : Fin B.nLeft × I => outerHost B A (li.1,source li.2))
      (fun li : Fin B.nLeft × I => outerHost B A (li.1,sink li.2)) (b₁ * b₂) := by
  rintro ⟨l,i⟩ p
  by_contra hnot
  have hshort : p.length < b₁ * b₂ := by omega
  obtain ⟨expanded,hpath,hweight,T,hT,hmap⟩ :=
    short_physical_walk_tree_support B outer.endpoint
      outer.loopless cutEndpoint hcut inner F₂ A
      (b₁ * b₂) girth l (source i) (sink i) p hshort
  have hlow := forest_root_distance_oneway B outer inner F₂ b₁ b₂ innerDistance
    T hT l (source i) (sink i) (outerDistance i) expanded hpath hmap
  exact hnot (hlow.trans hweight)


theorem physicalCut_empty [Fintype E₂] (A : ℕ) :
    physicalCut (F := Empty) (E := E₂) B (∅ : Set E₂) A = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨x,_,_⟩ := Finset.mem_map.mp he
  rcases x with ⟨l,f⟩ | ⟨r,e,he⟩
  · exact f.elim
  · exact he

/-- The leaner one-way tensor is the no-cut part of the existing physical
product.  This graph homomorphism retains every physical edge and every hop. -/
def tensorIntoPhysical [Fintype E₂]
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) :
    (tensorGraph B outer inner).deleted (∅ : Set (TensorEdge B E₂)) →g
      (physicalProduct B outer.endpoint outer.loopless
        (fun e : Empty => e.elim) (fun e => e.elim) inner 0).deleted
        (↑(physicalCut (F := Empty) B (∅ : Set E₂) 0)) where
  toFun := Sum.inl
  map_rel' := by
    rintro u v ⟨e,_,h | h⟩
    · refine ⟨Sum.inr e,?_,Or.inl ⟨?_,?_⟩⟩
      · rw [physicalCut_empty]
        simp
      · exact congrArg Sum.inl h.1
      · exact congrArg Sum.inl h.2
    · refine ⟨Sum.inr e,?_,Or.inr ⟨?_,?_⟩⟩
      · rw [physicalCut_empty]
        simp
      · exact congrArg Sum.inl h.1
      · exact congrArg Sum.inl h.2

/-- Actual ordinary undirected hop-distance multiplication on `tensorGraph`.
This is the distance theorem used by the uniform-hop-certificate route. -/
theorem tensor_distance [Fintype E₂] {I : Type*}
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂)
    (b₁ b₂ : ℕ) (source sink : I → V)
    (outerDistance : outer.OwnPairDistanceAtLeast (∅ : Set (Fin d)) source sink b₁)
    (innerDistance : inner.OwnPairDistanceAtLeast (∅ : Set E₂)
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (girth : B.GirthAtLeast (2*(b₁*b₂))) :
    (tensorGraph B outer inner).OwnPairDistanceAtLeast (∅ : Set (TensorEdge B E₂))
      (fun li : Fin B.nLeft × I => Sum.inl (li.1,source li.2))
      (fun li : Fin B.nLeft × I => Sum.inl (li.1,sink li.2)) (b₁*b₂) := by
  intro li p
  have h := physicalProduct_distance_oneway B outer
    (fun e : Empty => e.elim) (fun e => e.elim) inner (∅ : Set E₂)
    0 b₁ b₂ source sink outerDistance innerDistance girth li
    (p.map (tensorIntoPhysical B outer inner))
  change b₁*b₂ ≤ (p.map (tensorIntoPhysical B outer inner)).length at h
  rw [SimpleGraph.Walk.length_map] at h
  exact h

#print axioms physicalProduct_distance_oneway
#print axioms tensor_distance

end LiLi.Generalizations.BGS
