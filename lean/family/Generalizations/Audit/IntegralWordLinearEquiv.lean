import Generalizations.Algebra.IntegralWord
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The fixed integer word as an integer-linear equivalence

This supplies the actual algebraic equivalence required by the generic
dirty-workspace theorem. Locality and LUJ remain separate compiler obligations.
-/

namespace LiLi.Generalizations.Audit.IntegralWordLinearEquiv

open LiLi.Generalizations.Algebra

variable {ι A : Type*} [DecidableEq ι] [AddCommGroup A]

theorem gate_apply_add (gate : IntegralGate ι) (x y : ι → A) :
    gate.apply (x+y) = gate.apply x + gate.apply y := by
  funext i
  by_cases hi : i = gate.target
  · subst i
    simp only [IntegralGate.apply_target, Pi.add_apply, smul_add]
    abel
  · simp [IntegralGate.apply, hi]

theorem word_apply_add (word : List (IntegralGate ι)) (x y : ι → A) :
    evalIntegralWord word (x+y) =
      evalIntegralWord word x + evalIntegralWord word y := by
  induction word generalizing x y with
  | nil => rfl
  | cons gate word ih =>
    simp only [evalIntegralWord_cons, gate_apply_add, ih]

omit [DecidableEq ι] in
@[simp] theorem inverse_word_inverse (word : List (IntegralGate ι)) :
    inverseIntegralWord (inverseIntegralWord word) = word := by
  simp [inverseIntegralWord, List.map_reverse, List.map_map, Function.comp_def]

theorem word_apply_inverse (word : List (IntegralGate ι)) (x : ι → A) :
    evalIntegralWord word (evalIntegralWord (inverseIntegralWord word) x) = x := by
  simpa using eval_inverseIntegralWord (inverseIntegralWord word) x

def wordAddEquiv (word : List (IntegralGate ι)) : (ι → A) ≃+ (ι → A) where
  toFun := evalIntegralWord word
  invFun := evalIntegralWord (inverseIntegralWord word)
  left_inv := eval_inverseIntegralWord word
  right_inv := word_apply_inverse word
  map_add' := word_apply_add word

@[simp] theorem wordAddEquiv_apply (word : List (IntegralGate ι)) (x : ι → A) :
    wordAddEquiv word x = evalIntegralWord word x := rfl

/-- The integer-module instance is canonical for every additive abelian group.
No inverse of an integer coefficient is used. -/
def wordIntLinearEquiv (word : List (IntegralGate ι)) : (ι → A) ≃ₗ[ℤ] (ι → A) :=
  (wordAddEquiv word).toIntLinearEquiv

@[simp] theorem wordIntLinearEquiv_apply (word : List (IntegralGate ι)) (x : ι → A) :
    wordIntLinearEquiv (A := A) word x = evalIntegralWord word x := rfl

@[simp] theorem wordIntLinearEquiv_symm_apply
    (word : List (IntegralGate ι)) (x : ι → A) :
    (wordIntLinearEquiv (A := A) word).symm x =
      evalIntegralWord (inverseIntegralWord word) x := rfl

#print axioms wordIntLinearEquiv
#print axioms wordIntLinearEquiv_symm_apply

end LiLi.Generalizations.Audit.IntegralWordLinearEquiv

