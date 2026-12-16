import EmbeddingCompletion

namespace WidthTwoV2.LiteralGluing

open WidthTwoV2.Glue WidthTwoV2.CoordinateGlue
open WidthTwoV2.EmbeddingCompletion
open Module
set_option linter.unusedSectionVars false

variable {F : Type*} {A B V J : Type} [Field F] [Infinite F]
variable [Fintype A] [Fintype B] [Fintype V] [Fintype J] [DecidableEq A]

/-- The connected set of bags containing a given vertex. In a rooted tree an
edge can be traversed in either direction, but its path orientation is fixed. -/
inductive BagChain (mem : B→Prop) (path : B→List (B×B)) : B→B→Prop
  | zero : BagChain mem path a a
  | down : mem a → mem b → path b=(a,b)::path a → BagChain mem path b c → BagChain mem path a c
  | up : mem a → mem b → path a=(b,a)::path b → BagChain mem path b c → BagChain mem path a c

inductive CostWalk (co : V→V→Prop) (d : V→V→Nat) : V→V→Nat→Prop
  | zero : CostWalk co d a a 0
  | step : co a b → CostWalk co d b c k → CostWalk co d a c (d a b+k)

theorem distance_transport (N : Nat) {g : B×B→Matrix A A F}
    {p : List (B×B)} (hd : (PolynomialGlue.along g p).det≠0)
    (U W : Submodule F (A→F)) :
    Subspaces.distance N (transported g p U) (transported g p W) =
      Subspaces.distance N U W := by
  unfold Subspaces.distance transported
  rw [← Submodule.map_inf _ (Matrix.mulVec_injective_of_det_ne_zero hd),
    mapped_finrank _ hd]

theorem across_chain (member : B→V→Prop) (idx : V→J→A)
    (path : B→List (B×B)) {g : B×B→Matrix A A F}
    (hg : PolynomialGlue.Respects (fun e : B×B =>
      forbidden member (fun v => maskFrom (idx v)) e.1 e.2) g)
    (nd : ∀ e, (g e).det≠0) (v : V) {a b : B} (h : BagChain (fun x => member x v) path a b) :
    transported g (path a) (coordSpace (maskFrom (idx v))) =
      transported g (path b) (coordSpace (maskFrom (idx v))) := by
  induction h with
  | zero => rfl
  | down ma mb edge _ ih =>
      have h := transports_match g path (maskFrom (idx v)) edge (nd _) (fun i j hi hj =>
        hg _ i j ⟨v,ma,mb,hj,hi⟩)
      exact h.symm.trans ih
  | up ma mb edge _ ih =>
      have h := transports_match g path (maskFrom (idx v)) edge (nd _) (fun i j hi hj =>
        hg _ i j ⟨v,mb,ma,hj,hi⟩)
      exact h.trans ih

theorem walk_upper (N : Nat) (U : V→Submodule F (A→F))
    (dim : ∀ v, finrank F (U v)=N) (co : V→V→Prop) (d : V→V→Nat)
    (edgele : ∀ a b, co a b → Subspaces.distance N (U a) (U b) ≤ d a b)
    {a b : V} {k : Nat} (h : CostWalk co d a b k) :
    Subspaces.distance N (U a) (U b) ≤ k := by
  induction h with
  | zero => rw [Subspaces.distance,inf_idem,dim,Nat.sub_self]
  | @step a b c k eh _ ih =>
      have h₁ := Subspaces.distance_triangle N (U a) (U b) (U c) (dim _) (dim _) (dim _)
      have h₂ := edgele a b eh
      omega

-- This closes the dimension/rank gluing argument given the local axis data.
-- The graph-to-axis construction must produce 'chosen' and 'inj' for every
-- pair, and genuine shortest paths for 'walk'.
theorem exists_isometric_coordinates
    (member : B→V→Prop) (idx : V→J→A) (path : B→List (B×B))
    (home : V→B) (d : V→V→Nat)
    (_homeMem : ∀ v, member (home v) v)
    (conn : ∀ v b, member b v → BagChain (fun a => member a v) path (home v) b)
    (bInj : ∀ v, Function.Injective (idx v))
    (localExact : ∀ b u v, member b u → member b v →
      Subspaces.distance (Fintype.card J) (coordSpace (F:=F) (maskFrom (idx u)))
        (coordSpace (maskFrom (idx v))) = d u v)
    (walk : ∀ u v, ∃ cost ≤ d u v, CostWalk (fun x y =>
      ∃ b, member b x ∧ member b y) d u v cost)
    (witness : V×V→V→A→Bool) (Q : V×V→B→Reindex A)
    (compat : ∀ q b v, member b v → ∀ i, witness q v ((Q q b).fwd i)=maskFrom (idx v) i)
    (chosen : ∀ q : V×V, Fin (Fintype.card J + d q.1 q.2) → J ⊕ J)
    (inj : ∀ q : V×V, Function.Injective (fun i =>
      transformedColumn (Q q) path home idx q.1 q.2 (chosen q i))) :
    ∃ U : V→Submodule F (A→F),
      (∀ v, finrank F (U v)=Fintype.card J) ∧
      ∀ u v, Subspaces.distance (Fintype.card J) (U u) (U v) = d u v := by
  classical
  let N := Fintype.card J
  let mask := fun (e : B×B) => forbidden member (fun v => maskFrom (idx v)) e.1 e.2
  let spec : V×V → PolynomialGlue.Minor A J V := fun q =>
    ⟨N+d q.1 q.2,q.1,q.2,
      fun i => transformedColumn (Q q) path home idx q.1 q.2 (chosen q i),chosen q⟩
  have diag (e : B×B) (i : A) : ¬mask e i i :=
    not_forbidden_diagonal member (fun v => maskFrom (idx v)) e.1 e.2 i
  have witnessed (q : V×V) : ∃ g : B×B→Matrix A A F, PolynomialGlue.Respects mask g ∧
      (PolynomialGlue.minor path home idx (spec q) g).det ≠ 0 := by
    let g : B×B→Matrix A A F := fun e => permMatrix (links (Q q) e)
    refine ⟨g,permMatrix_mask member (fun v => maskFrom (idx v)) (witness q) (Q q) (compat q),?_⟩
    have hv := minor_identity (F:=F) (Q q) path home idx q.1 q.2 _ (chosen q) (inj q)
    change PolynomialGlue.minor path home idx (spec q) g = 1 at hv
    rw [hv,Matrix.det_one]
    exact one_ne_zero
  obtain ⟨g,gm,nd,nm⟩ := PolynomialGlue.exists_masked_common mask diag path home idx spec witnessed
  let U := fun v => transported g (path (home v)) (coordSpace (maskFrom (idx v)))
  have dU (v : V) : finrank F (U v)=N := by
    unfold U transported
    rw [mapped_finrank _ (along_det_ne_zero nd _),coord_dim _ (bInj v)]
  have agree (b v) (hb : member b v) :
      U v = transported g (path b) (coordSpace (maskFrom (idx v))) :=
    across_chain member idx path gm nd v (conn v b hb)
  refine ⟨U,dU,?_⟩
  intro u v
  apply Nat.le_antisymm
  · obtain ⟨cost,hc,hw⟩ := walk u v
    apply (walk_upper N U dU _ d ?_ hw).trans hc
    rintro a b ⟨c,hca,hcb⟩
    rw [agree c a hca,agree c b hcb,distance_transport N (along_det_ne_zero nd _),
      localExact c a b hca hcb]
  · have h := PolynomialGlue.rank_from_minor path home idx (spec (u,v)) g (nm (u,v))
    change N+d u v ≤ (PolynomialGlue.pairCols path home idx g u v).rank at h
    rw [pair_rank path home idx bInj] at h
    change N+d u v ≤ finrank F (U u ⊔ U v : Submodule F (A→F)) at h
    rw [Subspaces.distance_eq_sum_minus _ _ _ (dU u) (dU v)]
    omega

#print axioms exists_isometric_coordinates
end WidthTwoV2.LiteralGluing
