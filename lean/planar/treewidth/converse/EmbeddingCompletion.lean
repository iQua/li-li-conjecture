import CoordinateGlue
import SubspaceDistance

namespace WidthTwoV2.EmbeddingCompletion

open WidthTwoV2.CoordinateGlue WidthTwoV2.Glue
open Module
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {F : Type*} {A B V J : Type} [Field F] [Infinite F]
variable [Fintype A] [Fintype B] [Fintype V] [Fintype J] [DecidableEq A]

noncomputable def maskFrom (idx : J → A) (a : A) : Bool := by
  classical
  exact decide (∃ j, idx j=a)

theorem maskFrom_eq_true (idx : J → A) (a : A) :
    maskFrom idx a = true ↔ ∃ j, idx j=a := by
  classical
  simp [maskFrom]

noncomputable def coordEquiv (s : A → Bool) : ({a : A // s a=true} → F) ≃ₗ[F] coordSpace (F:=F) s := by
  classical
  refine
    { toFun := fun x => ⟨fun i => if h : s i=true then x ⟨i,h⟩ else 0, ?_⟩
      invFun := fun x i => x.val i
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro i hi
    simp [hi]
  · intro x y
    apply Subtype.ext
    ext i
    cases hi : s i <;> simp [hi]
  · intro r x
    apply Subtype.ext
    ext i
    cases hi : s i <;> simp [hi]
  · intro x
    funext i
    simp [i.property]
  · intro x
    apply Subtype.ext
    ext i
    cases hi : s i <;> simp [hi,show ∀ a, s a=false → x.val a=0 from x.property]

theorem coord_dim (idx : J → A) (h : Function.Injective idx) :
    finrank F (coordSpace (F:=F) (maskFrom idx)) = Fintype.card J := by
  classical
  let e : J ≃ {a : A // maskFrom idx a = true} :=
    Equiv.ofBijective (fun i => ⟨idx i,(maskFrom_eq_true _ _).2 ⟨i,rfl⟩⟩) (by
      constructor
      · intro i j his
        exact h (congrArg Subtype.val his)
      · intro a
        obtain ⟨i,hi⟩ := (maskFrom_eq_true _ _).1 a.property
        exact ⟨i,Subtype.ext hi⟩)
  rw [← (coordEquiv (F:=F) (maskFrom idx)).finrank_eq,Module.finrank_pi]
  exact (Fintype.card_congr e).symm

theorem coord_span (idx : J → A) (h : Function.Injective idx) :
    Submodule.span F (Set.range (fun i => (Pi.basisFun F A) (idx i))) =
      coordSpace (maskFrom idx) := by
  classical
  have li : LinearIndependent F (fun j => (Pi.basisFun F A) (idx j)) :=
    (Pi.basisFun F A).linearIndependent.comp idx h
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.2
    rintro _ ⟨j,rfl⟩ a ha
    have hh : a ≠ idx j := by
      intro he
      rw [he,(maskFrom_eq_true idx (idx j)).2 ⟨j,rfl⟩] at ha
      cases ha
    simp [Pi.basisFun_apply,hh]
  · rw [coord_dim idx h,finrank_span_eq_card li]

theorem along_det_ne_zero {g : B×B → Matrix A A F} (h : ∀ e, (g e).det≠0)
    (p : List (B×B)) : (PolynomialGlue.along g p).det≠0 := by
  induction p with
  | nil => simp [PolynomialGlue.along]
  | cons e es ih => rw [PolynomialGlue.along,Matrix.det_mul]; exact mul_ne_zero ih (h e)

def transported (g : B×B → Matrix A A F) (p : List (B×B)) (U : Submodule F (A→F)) :
    Submodule F (A→F) := U.map (PolynomialGlue.along g p).mulVecLin

theorem mapped_finrank (U : Submodule F (A→F)) {M : Matrix A A F} (hd : M.det≠0) :
    finrank F (U.map M.mulVecLin) = finrank F U := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro u v h
  exact Subtype.ext (Matrix.mulVec_injective_of_det_ne_zero hd h)

theorem stable_coord (s : A→Bool) {M : Matrix A A F} (hd : M.det≠0)
    (zero : ∀ i j, s i=false → s j=true → M i j=0) :
    (coordSpace s).map M.mulVecLin = coordSpace s := by
  refine Submodule.eq_of_le_of_finrank_le (masked_preserves s M zero) ?_
  rw [mapped_finrank _ hd]

theorem transports_match (g : B×B → Matrix A A F)
    (path : B→List (B×B)) (s : A→Bool) {a b : B}
    (edge : path b = (a,b)::path a)
    (hd : (g (a,b)).det≠0)
    (zero : ∀ i j, s i=false → s j=true → g (a,b) i j=0) :
    transported g (path b) (coordSpace s) = transported g (path a) (coordSpace s) := by
  rw [edge,transported,PolynomialGlue.along,Matrix.mulVecLin_mul,Submodule.map_comp,
    stable_coord s hd zero]
  rfl

theorem transported_span_columns (idx : J→A) (h : Function.Injective idx)
    (g : B×B → Matrix A A F) (p : List (B×B)) :
    transported g p (coordSpace (maskFrom idx)) =
      Submodule.span F (Set.range (fun j => (PolynomialGlue.along g p).col (idx j))) := by
  rw [transported,← coord_span idx h,Submodule.map_span,← Set.range_comp]
  congr 2
  funext j
  simp only [Function.comp_apply,Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]

theorem pair_rank (path : B→List (B×B)) (home : V→B) (idx : V→J→A)
    (hi : ∀ v, Function.Injective (idx v))
    (g : B×B → Matrix A A F) (u v : V) :
    (PolynomialGlue.pairCols path home idx g u v).rank =
      finrank F (transported g (path (home u)) (coordSpace (maskFrom (idx u))) ⊔
                  transported g (path (home v)) (coordSpace (maskFrom (idx v))) :
                  Submodule F (A→F)) := by
  rw [Matrix.rank_eq_finrank_span_cols,transported_span_columns _ (hi u),
    transported_span_columns _ (hi v),← Submodule.span_union]
  have hcol :
      (PolynomialGlue.pairCols path home idx g u v).col =
        Sum.elim (fun j => (PolynomialGlue.along g (path (home u))).col (idx u j))
          (fun j => (PolynomialGlue.along g (path (home v))).col (idx v j)) := by
    funext j i
    cases j <;> rfl
  rw [hcol, Set.Sum.elim_range]

#print axioms coord_dim
#print axioms stable_coord
#print axioms transports_match
#print axioms pair_rank
end WidthTwoV2.EmbeddingCompletion
