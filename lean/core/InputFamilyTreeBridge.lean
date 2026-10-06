import InputFamilyDistance
import InputFamilyRootExcursions
import InputFamilyProduct

/-!
# From actual forest excursions to the outer deleted graph

The primitive adjacency below is extracted from the actual first and last
connectors and the acyclic incidence support. It is not assumed as a property
of the full product route. The separate inner-cost induction then supplies
the cost of those primitive segments.
-/

namespace LiLi.InputFamilyTreeBridge

open LiLi.InputFamily LiLi.InputFamilyDistance LiLi.InputFamilyRootExcursions

variable {d k : ℕ} (B : ColoredCover d k)
variable {V E W E₂ : Type*}

theorem directedArc_deleted_adj (G : EdgeGraph V E) (F : Set E)
    (arcIndex : Fin d ≃ NoncutArc F) (c : Fin d) (b : Bool) :
    (G.deleted F).Adj (directedArc G F arcIndex c b) (directedArc G F arcIndex c (!b)) := by
  refine ⟨(arcIndex c).1.val,(arcIndex c).1.property,?_⟩
  cases hdir : (arcIndex c).2 <;> cases b <;> simp [directedArc,hdir]

theorem primitive_outer_adjacency
    (outer : EdgeGraph V E) (F₁ : Set E) (arcIndex : Fin d ≃ NoncutArc F₁)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (F₂ : Set E₂)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) {s t : V}
    (p : (expandedGraph B (directedArc outer F₁ arcIndex) inner F₂).Walk
      (Sum.inl (l,s)) (Sum.inl (l,t)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p)
    (hnil : ¬ p.Nil) (hroot : NoInternalRoot (fun v => Sum.inl (l,v)) p) :
    (outer.deleted F₁).Adj s t := by
  let arc := directedArc outer F₁ arcIndex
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
      simpa [hs,ht,arc] using directedArc_deleted_adj outer F₁ arcIndex (B.rightType r) b


/-- Compress actual primitive root excursions into an actual outer deleted
walk, charging the inner-distance cost proved by the nested-excursion induction. -/
theorem forest_root_distance
    (outer : EdgeGraph V E) (F₁ : Set E) (arcIndex : Fin d ≃ NoncutArc F₁)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (F₂ : Set E₂) (b₁ b₂ : ℕ)
    (innerDistance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) (s t : V)
    (outerDistance : ∀ q : (outer.deleted F₁).Walk s t, b₁ ≤ q.length)
    (p : (expandedGraph B (directedArc outer F₁ arcIndex) inner F₂).Walk
      (Sum.inl (l,s)) (Sum.inl (l,t)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p) :
    b₁ * b₂ ≤ weightedLength (physicalWeight B) p := by
  apply root_distance_multiplication (outer.deleted F₁) (fun v => Sum.inl (l,v))
    (by intro a b h; exact (Prod.mk.inj (Sum.inl.inj h)).2)
    (physicalWeight B) (incidenceVertex B) T b₁ b₂ _ p hp hm outerDistance
  intro a b q hq hqm hqn hqr
  have hadj := primitive_outer_adjacency B outer F₁ arcIndex inner F₂ T hT l q hq hqm hqn hqr
  refine ⟨hadj,?_⟩
  exact forest_outer_path_lower B (directedArc outer F₁ arcIndex)
    (directedArc_loopless outer F₁ arcIndex) inner F₂ b₂ innerDistance T hT
    l a b hadj.ne q hq hqm

/-- Actual deleted own-pair distance multiplication on the concrete physical
product. Short arbitrary undirected walks first produce an expanded simple
path and an acyclic incidence support; the proved forest argument rules them
out. There is no assumed product-distance or excursion-cost contract here. -/
theorem physicalProduct_distance {F I : Type*} [Fintype F] [Fintype E₂]
    (outer : EdgeGraph V E) (F₁ : Set E) (arcIndex : Fin d ≃ NoncutArc F₁)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (F₂ : Set E₂)
    (A b₁ b₂ : ℕ) (source sink : I → V)
    (outerDistance : outer.OwnPairDistanceAtLeast F₁ source sink b₁)
    (innerDistance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (girth : B.GirthAtLeast (2 * (b₁ * b₂))) :
    (physicalProduct B (directedArc outer F₁ arcIndex)
      (directedArc_loopless outer F₁ arcIndex) cutEndpoint hcut inner A).OwnPairDistanceAtLeast
      (↑(physicalCut (F := F) B F₂ A))
      (fun li : Fin B.nLeft × I => outerHost B A (li.1,source li.2))
      (fun li : Fin B.nLeft × I => outerHost B A (li.1,sink li.2)) (b₁ * b₂) := by
  rintro ⟨l,i⟩ p
  by_contra hnot
  have hshort : p.length < b₁ * b₂ := by omega
  obtain ⟨expanded,hpath,hweight,T,hT,hmap⟩ :=
    short_physical_walk_tree_support B (directedArc outer F₁ arcIndex)
      (directedArc_loopless outer F₁ arcIndex) cutEndpoint hcut inner F₂ A
      (b₁ * b₂) girth l (source i) (sink i) p hshort
  have hlow := forest_root_distance B outer F₁ arcIndex inner F₂ b₁ b₂ innerDistance
    T hT l (source i) (sink i) (outerDistance i) expanded hpath hmap
  exact hnot (hlow.trans hweight)

#print axioms primitive_outer_adjacency
#print axioms forest_root_distance
#print axioms physicalProduct_distance

end LiLi.InputFamilyTreeBridge
