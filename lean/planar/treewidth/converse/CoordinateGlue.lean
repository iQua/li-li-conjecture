import PolynomialGlue
import SupportGlue

namespace WidthTwoV2.CoordinateGlue

open WidthTwoV2.Glue
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {F J : Type*} {A B V : Type} [Field F] [Fintype A] [DecidableEq A]

def permMatrix (p : A → A) : Matrix A A F := fun i j => if i=p j then 1 else 0

theorem permMatrix_mask (member : B → V → Prop) (base witness : V → A → Bool)
    (Q : B → Reindex A)
    (compatible : ∀ b v, member b v → ∀ i,
      witness v ((Q b).fwd i) = base v i) :
    PolynomialGlue.Respects (fun e : B×B => forbidden member base e.1 e.2)
      (fun e => (permMatrix (F:=F) (links Q e))) := by
  intro e i j hj
  have h := shared_forbids_selected_entries member base (links Q)
    (links_shared member base witness Q compatible) hj
  simp [permMatrix,Ne.symm h]

theorem along_perm_columns (f : B × B → A → A) (p : List (B × B)) (i j : A) :
    PolynomialGlue.along (fun e => permMatrix (F:=F) (f e)) p i j =
      if i=Glue.along f p j then 1 else 0 := by
  induction p generalizing j with
  | nil =>
      by_cases h : i=j <;> simp [PolynomialGlue.along,Glue.along,Matrix.one_apply,h]
  | cons e es ih =>
      rw [PolynomialGlue.along,Matrix.mul_apply]
      rw [Finset.sum_eq_single (f e j)]
      · simp only [permMatrix,Glue.along]
        rw [ih]
        by_cases h : i = Glue.along f es (f e j) <;> simp [h]
      · intro k _ h
        simp [permMatrix,h]
      · simp

section PairWitness

variable [Fintype J]

def transformedColumn (Q : B → Reindex A) (path : B → List (B × B))
    (bag : V → B) (basis : V → J → A) (u v : V) : J ⊕ J → A
  | .inl j => Glue.along (links Q) (path (bag u)) (basis u j)
  | .inr j => Glue.along (links Q) (path (bag v)) (basis v j)

theorem pairCols_perm (Q : B → Reindex A) (path : B → List (B × B))
    (bag : V → B) (basis : V → J → A) (u v : V) (i : A) (j : J ⊕ J) :
    PolynomialGlue.pairCols path bag basis (fun e => permMatrix (F:=F) (links Q e)) u v i j =
      if i = transformedColumn Q path bag basis u v j then 1 else 0 := by
  cases j with
  | inl j =>
      exact along_perm_columns (links Q) (path (bag u)) i (basis u j)
  | inr j =>
      exact along_perm_columns (links Q) (path (bag v)) i (basis v j)

-- Once we name the distinct occupied coordinate columns on a pair,
-- that witness has an actual identity minor rather than an assumed rank.
theorem minor_identity (Q : B → Reindex A) (path : B → List (B × B))
    (bag : V → B) (basis : V → J → A) (u v : V) (k : Nat)
    (chosen : Fin k → J ⊕ J)
    (inj : Function.Injective (fun i => transformedColumn Q path bag basis u v (chosen i))) :
    PolynomialGlue.minor path bag basis
      ⟨k, u, v, fun i => transformedColumn Q path bag basis u v (chosen i), chosen⟩
      (fun e => permMatrix (F:=F) (links Q e)) = 1 := by
  ext i j
  change PolynomialGlue.pairCols path bag basis (fun e => permMatrix (F:=F) (links Q e)) u v
      (transformedColumn Q path bag basis u v (chosen i)) (chosen j) = _
  rw [pairCols_perm,Matrix.one_apply]
  by_cases h : i=j
  · simp [h]
  · have hi : transformedColumn Q path bag basis u v (chosen i) ≠
        transformedColumn Q path bag basis u v (chosen j) := fun e => h (inj e)
    simp [h,hi]

end PairWitness

/-- Subspace of vectors whose support is contained in a given coordinate mask. -/
def coordSpace (mask : A → Bool) : Submodule F (A → F) where
  carrier := {u | ∀ i, mask i=false → u i=0}
  add_mem' hx hy i hi := by simp [hx i hi,hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' a _ hx i hi := by simp [hx i hi]

-- For a coordinate subspace, entry-wise zero mask really does imply
-- forward invariance; it is not merely a polynomial-side assumption.
theorem masked_preserves (mask : A → Bool) (g : Matrix A A F)
    (zeros : ∀ i j, mask i=false → mask j=true → g i j=0) :
    (coordSpace (F:=F) mask).map g.mulVecLin ≤ coordSpace mask := by
  rintro u ⟨x,hx,rfl⟩
  intro i hi
  change (∑ j, g i j * x j) = 0
  apply Finset.sum_eq_zero
  intro j _
  cases h : mask j with
  | false =>
      have hz : x j=0 := hx j h
      simp [hz]
  | true =>
      simp [zeros i j hi h]

#print axioms permMatrix_mask
#print axioms minor_identity
#print axioms masked_preserves
end WidthTwoV2.CoordinateGlue
