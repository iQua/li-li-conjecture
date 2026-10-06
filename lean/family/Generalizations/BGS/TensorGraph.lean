import Generalizations.BGS.Incidence

/-!
# The one-direction-per-edge tensor graph

The vertex type is the canonical quotient presentation already justified by
`InputFamily.collapse_eq_iff_connector_equivalent`: outer vertices and private
inner nonterminals.  Only inner physical edges survive.  There are no dummy
zero-capacity antiparallel arcs and no assumed tensor graph.

This module establishes looplessness, distinct outer terminals, counts,
simplicity under the stated inner-edge condition, and a strict orientation
potential.  It does not yet establish connectedness, degree preservation,
the composed causal code, or the routing-distance lower bound.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

variable {d k : ℕ} (C : ColoredCover d k)

abbrev TensorVertex (V W : Type*) :=
  (Fin C.nLeft × V) ⊕ (Fin C.nRight × W)

abbrev TensorEdge (E : Type*) := Fin C.nRight × E

def tensorGraph {V W E : Type*} (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) :
    EdgeGraph (TensorVertex C V W) (TensorEdge C E) where
  endpoint p b := innerEmbedding C outer.endpoint p.1 (inner.endpoint p.2 b)
  loopless p := mapped_inner_edge_loopless C outer.endpoint outer.loopless inner p.1 p.2

/-- Exactly the ordinary no-parallel-physical-edges condition used by the base
`FiniteSeparation` structure, retaining both endpoint matchings. -/
def NoParallelEdges {V E : Type*} (G : EdgeGraph V E) : Prop :=
  ∀ e f : E,
    ((G.endpoint e false = G.endpoint f false ∧
      G.endpoint e true = G.endpoint f true) ∨
     (G.endpoint e false = G.endpoint f true ∧
      G.endpoint e true = G.endpoint f false)) → e = f

theorem tensor_vertex_count {V W : Type*} [Fintype V] [Fintype W] :
    Fintype.card (TensorVertex C V W) =
      C.nLeft * Fintype.card V + C.nRight * Fintype.card W := by
  simp [TensorVertex]

theorem tensor_edge_count {E : Type*} [Fintype E] :
    Fintype.card (TensorEdge C E) = C.nRight * Fintype.card E := by
  simp [TensorEdge]

theorem tensor_edge_count_of_multiplicity {E : Type*} [Fintype E]
    (q : ℕ) (hq : C.nRight = d*q) :
    Fintype.card (TensorEdge C E) = q*d*Fintype.card E := by
  rw [tensor_edge_count, hq]
  ring

theorem tensor_terminals_injective {V W I : Type*}
    (terminal : I → V) (hterminal : Function.Injective terminal) :
    Function.Injective (fun p : Fin C.nLeft × I =>
      (Sum.inl (p.1,terminal p.2) : TensorVertex C V W)) :=
  product_outer_terminals_injective terminal hterminal

theorem copy_eq_of_internal_endpoint {V W : Type*}
    (arc : Fin d → Bool → V) {r s : Fin C.nRight}
    {u v : (Fin k × Bool) ⊕ W} (w : W) (hu : u = Sum.inr w)
    (h : innerEmbedding C arc r u = innerEmbedding C arc s v) : r = s := by
  subst u
  rcases v with ⟨j,b⟩ | z
  · simp [innerEmbedding] at h
  · change Sum.inr (r,w) = Sum.inr (s,z) at h
    exact congrArg Prod.fst (Sum.inr.inj h)

/-- A private internal endpoint distinguishes different inner copies.  The
inner graph's simplicity then distinguishes edges within the same copy. -/
theorem tensor_noParallelEdges {V W E : Type*}
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (hsimple : NoParallelEdges inner)
    (hprivate : ∀ e : E, ∃ b w, inner.endpoint e b = Sum.inr w) :
    NoParallelEdges (tensorGraph C outer inner) := by
  rintro ⟨r,e⟩ ⟨s,f⟩ (h | h)
  · obtain ⟨b,w,hw⟩ := hprivate e
    have hrs : r = s := by
      cases b
      · exact copy_eq_of_internal_endpoint C outer.endpoint w hw h.1
      · exact copy_eq_of_internal_endpoint C outer.endpoint w hw h.2
    subst s
    have hinj := innerEmbedding_injective (W := W) C outer.endpoint outer.loopless r
    have hef : e = f := hsimple e f (Or.inl ⟨hinj h.1,hinj h.2⟩)
    subst f
    rfl
  · obtain ⟨b,w,hw⟩ := hprivate e
    have hrs : r = s := by
      cases b
      · exact copy_eq_of_internal_endpoint C outer.endpoint w hw h.1
      · exact copy_eq_of_internal_endpoint C outer.endpoint w hw h.2
    subst s
    have hinj := innerEmbedding_injective (W := W) C outer.endpoint outer.loopless r
    have hef : e = f := hsimple e f (Or.inr ⟨hinj h.1,hinj h.2⟩)
    subst f
    rfl

def tensorPotential {V W : Type*} (arc : Fin d → Bool → V)
    (outerPotential : V → ℚ) (innerPotential : ((Fin k × Bool) ⊕ W) → ℚ) :
    TensorVertex C V W → ℚ
  | Sum.inl (_,v) => outerPotential v
  | Sum.inr (r,w) =>
      outerPotential (arc (C.rightType r) false) +
        (outerPotential (arc (C.rightType r) true) -
         outerPotential (arc (C.rightType r) false)) * innerPotential (Sum.inr w)

theorem tensorPotential_embedding {V W : Type*} (arc : Fin d → Bool → V)
    (p : V → ℚ) (q : ((Fin k × Bool) ⊕ W) → ℚ)
    (hs : ∀ j, q (Sum.inl (j,false)) = 0)
    (ht : ∀ j, q (Sum.inl (j,true)) = 1)
    (r : Fin C.nRight) (v : (Fin k × Bool) ⊕ W) :
    tensorPotential C arc p q (innerEmbedding C arc r v) =
      p (arc (C.rightType r) false) +
        (p (arc (C.rightType r) true) - p (arc (C.rightType r) false))*q v := by
  rcases v with ⟨j,b⟩ | w
  · cases b <;> simp [innerEmbedding,tensorPotential,hs,ht]
  · rfl

/-- Every actual tensor edge strictly increases the explicitly constructed
rational potential.  This is the acyclicity input needed by scalar pipelining. -/
theorem tensorPotential_strict {V W E : Type*}
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (p : V → ℚ) (q : ((Fin k × Bool) ⊕ W) → ℚ)
    (hs : ∀ j, q (Sum.inl (j,false)) = 0)
    (ht : ∀ j, q (Sum.inl (j,true)) = 1)
    (hp : ∀ a, p (outer.endpoint a false) < p (outer.endpoint a true))
    (hq : ∀ e, q (inner.endpoint e false) < q (inner.endpoint e true))
    (e : TensorEdge C E) :
    tensorPotential C outer.endpoint p q ((tensorGraph C outer inner).endpoint e false) <
    tensorPotential C outer.endpoint p q ((tensorGraph C outer inner).endpoint e true) := by
  change tensorPotential C outer.endpoint p q
      (innerEmbedding C outer.endpoint e.1 (inner.endpoint e.2 false)) <
    tensorPotential C outer.endpoint p q
      (innerEmbedding C outer.endpoint e.1 (inner.endpoint e.2 true))
  rw [tensorPotential_embedding C outer.endpoint p q hs ht,
      tensorPotential_embedding C outer.endpoint p q hs ht]
  have hh := mul_lt_mul_of_pos_left (hq e.2) (sub_pos.mpr (hp (C.rightType e.1)))
  linarith

#print axioms tensor_noParallelEdges
#print axioms tensorPotential_strict

end LiLi.Generalizations.BGS
