import Generalizations.Algebra.IntegralWord

/-!
# Field-linearity regression for the fixed integer instruction list

This proves that the same integer gates and words are linear over any field.
It is independent of characteristic and does not invert any gate coefficient.
It does not replace the separate causal-code and graph compilation theorems.
-/

namespace LiLi.Generalizations.Audit

open LiLi.Generalizations.Algebra

variable {ι K : Type*} [DecidableEq ι] [Field K]

theorem integralGate_map_add (gate : IntegralGate ι) (x y : ι → K) :
    gate.apply (x + y) = gate.apply x + gate.apply y := by
  funext i
  by_cases hi : i = gate.target
  · subst i
    simp only [IntegralGate.apply_target, Pi.add_apply, smul_add]
    abel
  · simp [IntegralGate.apply, hi]

theorem integralGate_map_smul (gate : IntegralGate ι) (a : K) (x : ι → K) :
    gate.apply (a • x) = a • gate.apply x := by
  funext i
  by_cases hi : i = gate.target
  · subst i
    simp only [IntegralGate.apply_target, Pi.smul_apply, smul_add]
    congr 1
    exact smul_comm gate.coefficient a (x gate.control)
  · simp [IntegralGate.apply, hi]

/-- The universally chosen integer gate is a linear map over every field. -/
def integralGateLinearMap (gate : IntegralGate ι) : (ι → K) →ₗ[K] (ι → K) where
  toFun := gate.apply
  map_add' := integralGate_map_add gate
  map_smul' := integralGate_map_smul gate

@[simp] theorem integralGateLinearMap_apply (gate : IntegralGate ι) (x : ι → K) :
    integralGateLinearMap gate x = gate.apply x := rfl

theorem integralWord_map_add (word : List (IntegralGate ι)) (x y : ι → K) :
    evalIntegralWord word (x + y) =
      evalIntegralWord word x + evalIntegralWord word y := by
  induction word generalizing x y with
  | nil => rfl
  | cons gate word ih =>
    simp only [evalIntegralWord_cons, integralGate_map_add, ih]

theorem integralWord_map_smul (word : List (IntegralGate ι)) (a : K) (x : ι → K) :
    evalIntegralWord word (a • x) = a • evalIntegralWord word x := by
  induction word generalizing x with
  | nil => rfl
  | cons gate word ih =>
    simp only [evalIntegralWord_cons, integralGate_map_smul, ih]

/-- The word is fixed before the field is selected; this does not recompile it. -/
def integralWordLinearMap (word : List (IntegralGate ι)) :
    (ι → K) →ₗ[K] (ι → K) where
  toFun := evalIntegralWord word
  map_add' := integralWord_map_add word
  map_smul' := integralWord_map_smul word

@[simp] theorem integralWordLinearMap_apply (word : List (IntegralGate ι))
    (x : ι → K) : integralWordLinearMap word x = evalIntegralWord word x := rfl

/-- The inverse word is the inverse of the actual field-linear map, including
when some integer coefficients become zero in this field. -/
theorem integralWordLinearMap_inverse (word : List (IntegralGate ι)) (x : ι → K) :
    integralWordLinearMap (inverseIntegralWord word)
      (integralWordLinearMap word x) = x :=
  eval_inverseIntegralWord word x

#print axioms integralGateLinearMap
#print axioms integralWordLinearMap
#print axioms integralWordLinearMap_inverse

end LiLi.Generalizations.Audit

