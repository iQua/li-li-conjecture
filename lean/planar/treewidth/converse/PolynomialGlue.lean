import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace WidthTwoV2.PolynomialGlue

variable {F E A B V J Q : Type*} [Field F] [Infinite F]
variable [Fintype A] [DecidableEq A] [Fintype E] [Fintype Q] [Fintype J]

abbrev Vars (E A : Type*) := E × A × A

-- With coordinate subspaces on both sides of a link, all stabilizer
-- equations are just zeroes in specified matrix entries.
def Respects (forbidden : E → A → A → Prop) (g : E → Matrix A A F) : Prop :=
  ∀ e i j, forbidden e i j → g e i j = 0

noncomputable def symbolic (forbidden : E → A → A → Prop) (e : E) :
    Matrix A A (MvPolynomial (Vars E A) F) := by
  classical
  exact fun i j => if forbidden e i j then 0 else MvPolynomial.X (e,i,j)

noncomputable def concrete (forbidden : E → A → A → Prop) (t : Vars E A → F) (e : E) :
    Matrix A A F := by
  classical
  exact fun i j => if forbidden e i j then 0 else t (e,i,j)

theorem concrete_respects (forbidden : E → A → A → Prop) (t : Vars E A → F) :
    Respects forbidden (concrete forbidden t) := by
  classical
  intro e i j h
  simp [concrete,h]

theorem concrete_value (forbidden : E → A → A → Prop) {g : E → Matrix A A F}
    (hg : Respects forbidden g) :
    concrete forbidden (fun w => g w.1 w.2.1 w.2.2) = g := by
  classical
  funext e i j
  by_cases h : forbidden e i j
  · simp [concrete,h,hg e i j h]
  · simp [concrete,h]

theorem eval_symbolic (forbidden : E → A → A → Prop) (t : Vars E A → F) (e : E) :
    (MvPolynomial.eval t).mapMatrix (symbolic forbidden e) = concrete forbidden t e := by
  classical
  ext i j
  by_cases h : forbidden e i j <;>
    simp [RingHom.mapMatrix_apply,symbolic,concrete,h]

def along {S : Type*} [Semiring S] (g : E → Matrix A A S) : List E → Matrix A A S
  | [] => 1
  | e::es => along g es * g e

theorem eval_along (forbidden : E → A → A → Prop) (t : Vars E A → F) (p : List E) :
    (MvPolynomial.eval t).mapMatrix (along (symbolic forbidden) p) = along (concrete forbidden t) p := by
  induction p with
  | nil => simp [along]
  | cons e es ih => rw [along, along, map_mul, ih, eval_symbolic]

-- Concatenate transformed basis columns in the V2 pair-specific proof.
def pairCols {S : Type*} [Semiring S]
    (path : B → List E) (bag : V → B) (basis : V → J → A)
    (g : E → Matrix A A S) (u v : V) : Matrix A (J ⊕ J) S :=
  fun i col =>
    match col with
    | Sum.inl j => along g (path (bag u)) i (basis u j)
    | Sum.inr j => along g (path (bag v)) i (basis v j)

structure Minor (A J V : Type*) where
  size : Nat
  u : V
  v : V
  row : Fin size → A
  col : Fin size → J ⊕ J

def minor {S : Type*} [Semiring S]
    (path : B → List E) (bag : V → B) (basis : V → J → A)
    (spec : Minor A J V) (g : E → Matrix A A S) :
    Matrix (Fin spec.size) (Fin spec.size) S :=
  (pairCols path bag basis g spec.u spec.v).submatrix spec.row spec.col

theorem eval_minor (forbidden : E → A → A → Prop) (t : Vars E A → F)
    (path : B → List E) (bag : V → B) (basis : V → J → A) (spec : Minor A J V) :
    (MvPolynomial.eval t).mapMatrix (minor path bag basis spec (symbolic forbidden)) =
      minor path bag basis spec (concrete forbidden t) := by
  ext i j
  have hu := congrFun (congrFun (eval_along forbidden t (path (bag spec.u))) (spec.row i))
  have hv := congrFun (congrFun (eval_along forbidden t (path (bag spec.v))) (spec.row i))
  cases hc : spec.col j with
  | inl k =>
      simpa [RingHom.mapMatrix_apply,minor,Matrix.submatrix,pairCols,hc] using hu (basis spec.u k)
  | inr k =>
      simpa [RingHom.mapMatrix_apply,minor,Matrix.submatrix,pairCols,hc] using hv (basis spec.v k)

theorem simultaneous (p : Q → MvPolynomial (Vars E A) F)
    (witness : ∀ j, ∃ t, MvPolynomial.eval t (p j) ≠ 0) :
    ∃ t : Vars E A → F, ∀ j, MvPolynomial.eval t (p j) ≠ 0 := by
  classical
  have hnz : ∀ j, p j ≠ 0 := by
    intro j h
    obtain ⟨t,ht⟩ := witness j
    simp [h] at ht
  let prod := ∏ j, p j
  have hp : prod ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hnz i)
  have exist : ∃ t : Vars E A → F, MvPolynomial.eval t prod ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (MvPolynomial.funext (fun t => by simpa using h t))
  obtain ⟨t,ht⟩ := exist
  have hprod : (∏ j, MvPolynomial.eval t (p j)) ≠ 0 := by
    simpa only [prod,map_prod] using ht
  exact ⟨t,fun j => Finset.prod_ne_zero_iff.mp hprod _ (Finset.mem_univ j)⟩

-- One masked family simultaneously satisfies every pair's minor and every
-- link's invertibility determinant. Independent pair witnesses suffice.
theorem exists_masked_common
    (forbidden : E → A → A → Prop) (diag : ∀ e i, ¬ forbidden e i i)
    (path : B → List E) (bag : V → B) (basis : V → J → A)
    (spec : Q → Minor A J V)
    (witness : ∀ q, ∃ g : E → Matrix A A F, Respects forbidden g ∧
      (minor path bag basis (spec q) g).det ≠ 0) :
    ∃ g : E → Matrix A A F, Respects forbidden g ∧ (∀ e, (g e).det ≠ 0) ∧
      (∀ q, (minor path bag basis (spec q) g).det ≠ 0) := by
  classical
  let p : E ⊕ Q → MvPolynomial (Vars E A) F := fun j =>
    match j with
    | Sum.inl e => (symbolic forbidden e).det
    | Sum.inr q => (minor path bag basis (spec q) (symbolic forbidden)).det
  have all : ∀ j, ∃ t, MvPolynomial.eval t (p j) ≠ 0 := by
    intro j
    cases j with
    | inl e =>
        let g : E → Matrix A A F := fun _ => 1
        have hg : Respects forbidden g := by
          intro e i j h
          have hn : i ≠ j := fun eq => diag e i (eq ▸ h)
          simp [g,Matrix.one_apply_ne hn]
        let t : Vars E A → F := fun w => g w.1 w.2.1 w.2.2
        refine ⟨t,?_⟩
        change MvPolynomial.eval t (symbolic forbidden e).det ≠ 0
        rw [RingHom.map_det,eval_symbolic,concrete_value forbidden hg]
        simp [g]
    | inr q =>
        obtain ⟨g,hg,hn⟩ := witness q
        let t : Vars E A → F := fun w => g w.1 w.2.1 w.2.2
        refine ⟨t,?_⟩
        change MvPolynomial.eval t (minor path bag basis (spec q) (symbolic forbidden)).det ≠ 0
        rw [RingHom.map_det,eval_minor,concrete_value forbidden hg]
        exact hn
  obtain ⟨t,ht⟩ := simultaneous p all
  refine ⟨concrete forbidden t, concrete_respects _ _, ?_, ?_⟩
  · intro e
    have h := ht (Sum.inl e)
    change MvPolynomial.eval t (symbolic forbidden e).det ≠ 0 at h
    rwa [RingHom.map_det,eval_symbolic] at h
  · intro q
    have h := ht (Sum.inr q)
    change MvPolynomial.eval t (minor path bag basis (spec q) (symbolic forbidden)).det ≠ 0 at h
    rwa [RingHom.map_det,eval_minor] at h

theorem rank_from_minor
    (path : B → List E) (bag : V → B) (basis : V → J → A)
    (spec : Minor A J V) (g : E → Matrix A A F)
    (h : (minor path bag basis spec g).det ≠ 0) :
    spec.size ≤ (pairCols path bag basis g spec.u spec.v).rank := by
  have hu : IsUnit (minor path bag basis spec g) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have hr := Matrix.rank_submatrix_le (pairCols path bag basis g spec.u spec.v) spec.row spec.col
  change (minor path bag basis spec g).rank ≤ _ at hr
  simpa [Matrix.rank_of_isUnit _ hu] using hr

#print axioms exists_masked_common
#print axioms rank_from_minor
end WidthTwoV2.PolynomialGlue
