import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Reversible algebra used by the candidate Li–Li construction

This file proves an algebraic interface, not the network-coding conjecture.
In particular `L (U (J s)) = s` is an explicit hypothesis; constructing a causal
code with that property, physical locality, and its gate/layer budgets are
separate obligations.

All workspace statements quantify over every `z`. No actual input coordinate
is assumed to be zero. Function composition and `chronologicalProduct` below
both use the chronological convention: the first listed operation acts first.

Source under audit: frozen candidate argument, Section 3; original target:
Li and Li, Allerton 2004, Section 3.2, Propositions 3.1–3.4.
-/

namespace LiLi.Algebra

/-- Workspace, source bank, and target bank, respectively. -/
abbrev State (Z S : Type*) := Z × S × S

section Reversible

variable {R Z S : Type*} [Ring R]
variable [AddCommGroup Z] [Module R Z] [AddCommGroup S] [Module R S]

/-- Extend a workspace equivalence by the identity on the two logical banks. -/
def workspace (U : Z ≃ₗ[R] Z) (x : State Z S) : State Z S :=
  (U x.1, x.2.1, x.2.2)

def inject (J : S →ₗ[R] Z) (x : State Z S) : State Z S :=
  (x.1 + J x.2.1, x.2.1, x.2.2)

def injectInv (J : S →ₗ[R] Z) (x : State Z S) : State Z S :=
  (x.1 - J x.2.1, x.2.1, x.2.2)

def decode (L : Z →ₗ[R] S) (x : State Z S) : State Z S :=
  (x.1, x.2.1, x.2.2 + L x.1)

def decodeInv (L : Z →ₗ[R] S) (x : State Z S) : State Z S :=
  (x.1, x.2.1, x.2.2 - L x.1)

/-- `U⁻¹`, then injection `V`, then `U`: matrix convention `H = U V U⁻¹`. -/
def conjugatedInjection (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z)
    (x : State Z S) : State Z S :=
  workspace U (inject J (workspace U.symm x))

/-- The actual inverse word `U⁻¹`, then `V⁻¹`, then `U`. -/
def conjugatedInjectionInv (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z)
    (x : State Z S) : State Z S :=
  workspace U (injectInv J (workspace U.symm x))

theorem conjugatedInjection_apply (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z)
    (z : Z) (s t : S) :
    conjugatedInjection U J (z, s, t) = (z + U (J s), s, t) := by
  simp [conjugatedInjection, workspace, inject]

theorem conjugatedInjectionInv_apply (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z)
    (z : Z) (s t : S) :
    conjugatedInjectionInv U J (z, s, t) = (z - U (J s), s, t) := by
  simp [conjugatedInjectionInv, workspace, injectInv]

theorem conjugatedInjection_leftInverse (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z) :
    Function.LeftInverse (conjugatedInjectionInv U J) (conjugatedInjection U J) := by
  rintro ⟨z, s, t⟩
  simp [conjugatedInjection_apply, conjugatedInjectionInv_apply]

theorem conjugatedInjection_rightInverse (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z) :
    Function.RightInverse (conjugatedInjectionInv U J) (conjugatedInjection U J) := by
  rintro ⟨z, s, t⟩
  simp [conjugatedInjection_apply, conjugatedInjectionInv_apply]

theorem decode_leftInverse (L : Z →ₗ[R] S) :
    Function.LeftInverse (decodeInv L) (decode L) := by
  rintro ⟨z, s, t⟩
  simp [decode, decodeInv]

theorem decode_rightInverse (L : Z →ₗ[R] S) :
    Function.RightInverse (decodeInv L) (decode L) := by
  rintro ⟨z, s, t⟩
  simp [decode, decodeInv]

/-- The chronological word `H, D, H⁻¹, D⁻¹`. -/
def commutator (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z) (L : Z →ₗ[R] S)
    (x : State Z S) : State Z S :=
  decodeInv L (conjugatedInjectionInv U J (decode L (conjugatedInjection U J x)))

/-- The exact dirty-workspace formula, before imposing the decoder identity. -/
theorem commutator_apply (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z) (L : Z →ₗ[R] S)
    (z : Z) (s t : S) :
    commutator U J L (z, s, t) = (z, s, t + L (U (J s))) := by
  simp only [commutator, conjugatedInjection_apply, decode,
    conjugatedInjectionInv_apply, add_sub_cancel_right, decodeInv, map_add]
  congr 2
  abel

/-- The full-space shear follows from `L U J = I`, for arbitrary workspace. -/
theorem dirty_workspace_shear (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z) (L : Z →ₗ[R] S)
    (hLUJ : ∀ s, L (U (J s)) = s) (z : Z) (s t : S) :
    commutator U J L (z, s, t) = (z, s, t + s) := by
  rw [commutator_apply, hLUJ]

/-- Linear-map equation form of the same interface. -/
theorem dirty_workspace_shear_of_comp_eq_id
    (U : Z ≃ₗ[R] Z) (J : S →ₗ[R] Z) (L : Z →ₗ[R] S)
    (hLUJ : L.comp (U.toLinearMap.comp J) = LinearMap.id)
    (z : Z) (s t : S) :
    commutator U J L (z, s, t) = (z, s, t + s) := by
  apply dirty_workspace_shear U J L _ z s t
  intro a
  exact LinearMap.congr_fun hLUJ a

end Reversible

section Shears

variable {Z S : Type*} [AddCommMonoid S]

def forwardShear (x : State Z S) : State Z S := (x.1, x.2.1, x.2.2 + x.2.1)

def reverseShear (x : State Z S) : State Z S := (x.1, x.2.1 + x.2.2, x.2.2)

/-- In exponent two, the three chronological shears swap both banks, fixing `z`. -/
theorem three_shears_swap (hTwo : ∀ s : S, s + s = 0) (z : Z) (s t : S) :
    forwardShear (reverseShear (forwardShear (z, s, t))) = (z, t, s) := by
  have hs : s + (t + s) = t := by
    calc
      s + (t + s) = t + (s + s) := by abel
      _ = t := by rw [hTwo, add_zero]
  have ht : (t + s) + t = s := by
    calc
      (t + s) + t = s + (t + t) := by abel
      _ = s := by rw [hTwo, add_zero]
  simp only [forwardShear, reverseShear, hs, ht]

/-- Explicit F₂ vector-space specialization, not an unproved characteristic assumption. -/
theorem three_shears_swap_f2 {ι : Type*} (z : Z) (s t : ι → ZMod 2) :
    forwardShear (reverseShear (forwardShear (z, s, t))) = (z, t, s) := by
  apply three_shears_swap
  intro a
  funext i
  change a i + a i = 0
  exact CharTwo.add_self_eq_zero (a i)

end Shears

section ChronologicalMatrices

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- With column vectors, the first listed gate is the rightmost matrix factor. -/
def chronologicalProduct : List (Matrix ι ι R) → Matrix ι ι R
  | [] => 1
  | g :: gs => chronologicalProduct gs * g

@[simp] theorem chronologicalProduct_nil :
    chronologicalProduct ([] : List (Matrix ι ι R)) = 1 := rfl

@[simp] theorem chronologicalProduct_cons (g : Matrix ι ι R) (gs) :
    chronologicalProduct (g :: gs) = chronologicalProduct gs * g := rfl

theorem chronologicalProduct_append (gs hs : List (Matrix ι ι R)) :
    chronologicalProduct (gs ++ hs) = chronologicalProduct hs * chronologicalProduct gs := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [ih, Matrix.mul_assoc]

/-- Reverse chronological order and transpose each gate. -/
def transposeCircuit (gs : List (Matrix ι ι R)) : List (Matrix ι ι R) :=
  gs.reverse.map Matrix.transpose

theorem chronologicalProduct_transposeCircuit (gs : List (Matrix ι ι R)) :
    chronologicalProduct (transposeCircuit gs) = (chronologicalProduct gs).transpose := by
  induction gs with
  | nil => simp [transposeCircuit]
  | cons g gs ih =>
      have ih' : chronologicalProduct (gs.reverse.map Matrix.transpose) =
          (chronologicalProduct gs).transpose := ih
      simp only [transposeCircuit, List.reverse_cons, List.map_append, List.map_singleton,
        chronologicalProduct_append, chronologicalProduct_cons, chronologicalProduct_nil,
        one_mul, Matrix.transpose_mul, ih']

/-- Matrix of adding `a` times the control coordinate into the target coordinate. -/
def additionMatrix (control target : ι) (a : R) : Matrix ι ι R :=
  1 + Matrix.single target control a

omit [Fintype ι] in
theorem additionMatrix_transpose (control target : ι) (a : R) :
    (additionMatrix control target a).transpose = additionMatrix target control a := by
  simp [additionMatrix, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]

/-- This is the actual in-place register update, including its retained control. -/
theorem additionMatrix_mulVec (control target : ι) (a : R) (x : ι → R) :
    (additionMatrix control target a).mulVec x =
      Function.update x target (x target + a * x control) := by
  rw [additionMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext i
  by_cases hi : i = target
  · subst i
    simp
  · simp [Function.update_of_ne hi]

/-- Matrix semantics agrees with left-to-right gate execution, not reverse execution. -/
theorem chronologicalProduct_mulVec (gs : List (Matrix ι ι R)) (x : ι → R) :
    (chronologicalProduct gs).mulVec x = gs.foldl (fun y g => g.mulVec y) x := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
      simp only [chronologicalProduct_cons, List.foldl_cons, ← Matrix.mulVec_mulVec]
      exact ih _

end ChronologicalMatrices

section ShearMatrices

variable {R W I : Type*} [CommSemiring R] [DecidableEq W] [DecidableEq I]

/-- Coordinate names: workspace, source bank, target bank. -/
abbrev Coord (W I : Type*) := W ⊕ (I ⊕ I)

def packState (x : State (W → R) (I → R)) : Coord W I → R
  | Sum.inl w => x.1 w
  | Sum.inr (Sum.inl i) => x.2.1 i
  | Sum.inr (Sum.inr i) => x.2.2 i

def unpackState (x : Coord W I → R) : State (W → R) (I → R) :=
  (fun w => x (Sum.inl w), fun i => x (Sum.inr (Sum.inl i)),
    fun i => x (Sum.inr (Sum.inr i)))

omit [CommSemiring R] [DecidableEq W] [DecidableEq I] in
@[simp] theorem unpackState_packState (x : State (W → R) (I → R)) :
    unpackState (packState x) = x := by
  rcases x with ⟨z, s, t⟩
  rfl

omit [CommSemiring R] [DecidableEq W] [DecidableEq I] in
@[simp] theorem packState_unpackState (x : Coord W I → R) :
    packState (unpackState x) = x := by
  funext i
  rcases i with w | (s | t) <;> rfl

def forwardBlock : Matrix (Coord W I) (Coord W I) R
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
  | _, _ => 0

def reverseBlock : Matrix (Coord W I) (Coord W I) R
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => if i = j then 1 else 0
  | _, _ => 0

def forwardShearMatrix : Matrix (Coord W I) (Coord W I) R := 1 + forwardBlock

def reverseShearMatrix : Matrix (Coord W I) (Coord W I) R := 1 + reverseBlock

/-- Transposition of the full shear fixes the workspace and reverses the logical shear. -/
theorem forwardShearMatrix_transpose :
    (forwardShearMatrix : Matrix (Coord W I) (Coord W I) R).transpose =
      reverseShearMatrix := by
  rw [forwardShearMatrix, Matrix.transpose_add, Matrix.transpose_one, reverseShearMatrix]
  congr 1
  ext i j
  rcases i with w | (s | t) <;> rcases j with w' | (s' | t') <;>
    simp [forwardBlock, reverseBlock, Matrix.transpose_apply, eq_comm]

variable [Fintype W] [Fintype I]

theorem forwardShearMatrix_mulVec (x : Coord W I → R) :
    (forwardShearMatrix : Matrix (Coord W I) (Coord W I) R).mulVec x =
      packState (forwardShear (unpackState x)) := by
  rw [forwardShearMatrix, Matrix.add_mulVec, Matrix.one_mulVec]
  funext i
  rcases i with w | (s | t) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, forwardBlock,
      packState, unpackState, forwardShear]

theorem reverseShearMatrix_mulVec (x : Coord W I → R) :
    (reverseShearMatrix : Matrix (Coord W I) (Coord W I) R).mulVec x =
      packState (reverseShear (unpackState x)) := by
  rw [reverseShearMatrix, Matrix.add_mulVec, Matrix.one_mulVec]
  funext i
  rcases i with w | (s | t) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, reverseBlock,
      packState, unpackState, reverseShear]

end ShearMatrices

section BinaryCircuitInterface

variable {W I : Type*} [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I]

omit [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I] in
/-- Both forward shears are the explicit dirty-workspace commutator. The middle
reverse shear is realized by the transposed word in the theorem below. -/
theorem dirty_workspace_swap
    (U : (W → ZMod 2) ≃ₗ[ZMod 2] (W → ZMod 2))
    (J : (I → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2))
    (L : (W → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))
    (hLUJ : ∀ s, L (U (J s)) = s)
    (z : W → ZMod 2) (s t : I → ZMod 2) :
    commutator U J L (reverseShear (commutator U J L (z, s, t))) = (z, t, s) := by
  have hForward : commutator U J L = forwardShear := by
    funext x
    rcases x with ⟨w, a, b⟩
    exact dirty_workspace_shear U J L hLUJ w a b
  rw [hForward]
  exact three_shears_swap_f2 z s t

/-- Derive the full matrix from the proved commutator identity. `hRealizes` is
only a representation bridge from a circuit matrix to its explicit word; it
must be proved by a concrete compiler before applying this theorem to a code. -/
theorem matrix_eq_forward_of_realizes_commutator
    (U : (W → ZMod 2) ≃ₗ[ZMod 2] (W → ZMod 2))
    (J : (I → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2))
    (L : (W → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))
    (hLUJ : ∀ s, L (U (J s)) = s)
    (A : Matrix (Coord W I) (Coord W I) (ZMod 2))
    (hRealizes : ∀ x, A.mulVec x = packState (commutator U J L (unpackState x))) :
    A = forwardShearMatrix := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [hRealizes, forwardShearMatrix_mulVec]
  rw [dirty_workspace_shear U J L hLUJ]
  rfl

/-- A gate list implementing the explicit commutator has a reversed-transposed
list implementing the reverse shear on all coordinates. -/
theorem transposed_circuit_reverse_shear
    (U : (W → ZMod 2) ≃ₗ[ZMod 2] (W → ZMod 2))
    (J : (I → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2))
    (L : (W → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))
    (hLUJ : ∀ s, L (U (J s)) = s)
    (gs : List (Matrix (Coord W I) (Coord W I) (ZMod 2)))
    (hRealizes : ∀ x, (chronologicalProduct gs).mulVec x =
      packState (commutator U J L (unpackState x)))
    (x : Coord W I → ZMod 2) :
    (chronologicalProduct (transposeCircuit gs)).mulVec x =
      packState (reverseShear (unpackState x)) := by
  rw [chronologicalProduct_transposeCircuit,
    matrix_eq_forward_of_realizes_commutator U J L hLUJ _ hRealizes,
    forwardShearMatrix_transpose, reverseShearMatrix_mulVec]

/-- The exact full-space permutation for the three-shear chronological word. -/
theorem binary_three_shear_matrix_word (x : Coord W I → ZMod 2) :
    (chronologicalProduct
      ([forwardShearMatrix, reverseShearMatrix, forwardShearMatrix] :
        List (Matrix (Coord W I) (Coord W I) (ZMod 2)))).mulVec x =
      packState ((unpackState x).1, (unpackState x).2.2, (unpackState x).2.1) := by
  simp only [chronologicalProduct_cons, chronologicalProduct_nil, one_mul,
    ← Matrix.mulVec_mulVec, forwardShearMatrix_mulVec, reverseShearMatrix_mulVec,
    unpackState_packState]
  rw [three_shears_swap_f2]

/-- The actual concatenated circuit word, not merely three abstract matrices. -/
theorem realized_three_shear_circuit_swap
    (U : (W → ZMod 2) ≃ₗ[ZMod 2] (W → ZMod 2))
    (J : (I → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2))
    (L : (W → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))
    (hLUJ : ∀ s, L (U (J s)) = s)
    (gs : List (Matrix (Coord W I) (Coord W I) (ZMod 2)))
    (hRealizes : ∀ x, (chronologicalProduct gs).mulVec x =
      packState (commutator U J L (unpackState x)))
    (x : Coord W I → ZMod 2) :
    (chronologicalProduct (gs ++ transposeCircuit gs ++ gs)).mulVec x =
      packState ((unpackState x).1, (unpackState x).2.2, (unpackState x).2.1) := by
  have hForward := matrix_eq_forward_of_realizes_commutator U J L hLUJ _ hRealizes
  simp only [chronologicalProduct_append, chronologicalProduct_transposeCircuit,
    hForward, forwardShearMatrix_transpose, ← Matrix.mulVec_mulVec,
    forwardShearMatrix_mulVec, reverseShearMatrix_mulVec, unpackState_packState]
  rw [three_shears_swap_f2]

end BinaryCircuitInterface

section WordCosts

variable {G : Type*}

/-- A nonnegative charge for each elementary gate (e.g. one physical edge use). -/
def wordWeight (weight : G → ℕ) (gs : List G) : ℕ := (gs.map weight).sum

@[simp] theorem wordWeight_append (weight : G → ℕ) (gs hs : List G) :
    wordWeight weight (gs ++ hs) = wordWeight weight gs + wordWeight weight hs := by
  simp [wordWeight]

@[simp] theorem wordWeight_reverse (weight : G → ℕ) (gs : List G) :
    wordWeight weight gs.reverse = wordWeight weight gs := by
  simp [wordWeight, List.map_reverse]

theorem wordWeight_transpose (weight : G → ℕ) (transpose : G → G)
    (hWeight : ∀ g, weight (transpose g) = weight g) (gs : List G) :
    wordWeight weight (gs.reverse.map transpose) = wordWeight weight gs := by
  simp [wordWeight, List.map_map, Function.comp_def, hWeight, List.map_reverse]

/-- For self-inverse elementary gates, this is the actual expanded chronological
word `H, D, H⁻¹, D⁻¹`, with `H = U⁻¹; V; U`.
Its semantics is a separate issue from this purely combinatorial definition. -/
def commutatorWord (u v d : List G) : List G :=
  u.reverse ++ v ++ u ++ d ++ u.reverse ++ v.reverse ++ u ++ d.reverse

/-- A shear, its reversed-transposed word, then the original shear. -/
def threeShearWord (transpose : G → G) (u v d : List G) : List G :=
  let f := commutatorWord u v d
  f ++ f.reverse.map transpose ++ f

theorem commutatorWord_weight (weight : G → ℕ) (u v d : List G) :
    wordWeight weight (commutatorWord u v d) =
      4 * wordWeight weight u + 2 * wordWeight weight v + 2 * wordWeight weight d := by
  simp only [commutatorWord, wordWeight_append, wordWeight_reverse]
  omega

/-- Twelve U charges, once local injection and decoding are proved uncharged.
The weight may select any particular physical edge or any chosen edge set.
This is not by itself a proof that the corresponding layers are disjoint. -/
theorem threeShearWord_weight (weight : G → ℕ) (transpose : G → G)
    (hWeight : ∀ g, weight (transpose g) = weight g) (u v d : List G)
    (hV : wordWeight weight v = 0) (hD : wordWeight weight d = 0) :
    wordWeight weight (threeShearWord transpose u v d) = 12 * wordWeight weight u := by
  simp only [threeShearWord, wordWeight_append, wordWeight_transpose weight transpose hWeight,
    commutatorWord_weight, hV, hD]
  omega

end WordCosts

/-! `#print axioms` is intentionally part of the compiler-visible audit surface. -/
#print axioms dirty_workspace_shear
#print axioms dirty_workspace_shear_of_comp_eq_id
#print axioms three_shears_swap_f2
#print axioms chronologicalProduct_transposeCircuit
#print axioms additionMatrix_transpose
#print axioms forwardShearMatrix_transpose
#print axioms additionMatrix_mulVec
#print axioms chronologicalProduct_mulVec
#print axioms matrix_eq_forward_of_realizes_commutator
#print axioms transposed_circuit_reverse_shear
#print axioms binary_three_shear_matrix_word
#print axioms dirty_workspace_swap
#print axioms realized_three_shear_circuit_swap
#print axioms threeShearWord_weight

end LiLi.Algebra
