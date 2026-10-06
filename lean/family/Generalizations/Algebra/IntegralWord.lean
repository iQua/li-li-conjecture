import Algebra

/-!
# Reversible integer transvections on arbitrary abelian alphabets

All coefficients and gate positions are fixed before an alphabet is chosen.
This module proves only algebraic word semantics. It supplies no causal-code
construction, locality certificate, or graph throughput theorem by itself.
-/

namespace LiLi.Generalizations.Algebra

variable {ι A : Type*} [DecidableEq ι] [AddCommGroup A]

structure IntegralGate (ι : Type*) where
  control : ι
  target : ι
  coefficient : ℤ
  distinct : control ≠ target

namespace IntegralGate

def apply (g : IntegralGate ι) (x : ι → A) : ι → A :=
  Function.update x g.target (x g.target + g.coefficient • x g.control)

def inverse (g : IntegralGate ι) : IntegralGate ι :=
  { g with coefficient := -g.coefficient }

def transpose (g : IntegralGate ι) : IntegralGate ι where
  control := g.target
  target := g.control
  coefficient := g.coefficient
  distinct := g.distinct.symm

@[simp] theorem apply_control (g : IntegralGate ι) (x : ι → A) :
    g.apply x g.control = x g.control := by
  simp [apply, g.distinct]

@[simp] theorem apply_target (g : IntegralGate ι) (x : ι → A) :
    g.apply x g.target = x g.target + g.coefficient • x g.control := by
  simp [apply]

theorem apply_other (g : IntegralGate ι) (x : ι → A) (i : ι)
    (hi : i ≠ g.target) : g.apply x i = x i := by
  simp [apply, hi]

@[simp] theorem inverse_apply_apply (g : IntegralGate ι) (x : ι → A) :
    g.inverse.apply (g.apply x) = x := by
  funext i
  by_cases hi : i = g.target
  · subst i
    simp [inverse, apply, g.distinct, neg_smul]
  · simp [inverse, apply, hi]

omit [DecidableEq ι] in
@[simp] theorem inverse_inverse (g : IntegralGate ι) :
    g.inverse.inverse = g := by
  cases g
  simp [inverse]

@[simp] theorem apply_inverse_apply (g : IntegralGate ι) (x : ι → A) :
    g.apply (g.inverse.apply x) = x := by
  simpa using inverse_apply_apply g.inverse x

/-- Invertibility uses coefficient negation, never division by a coefficient. -/
def equiv (g : IntegralGate ι) : (ι → A) ≃ (ι → A) where
  toFun := g.apply
  invFun := g.inverse.apply
  left_inv := g.inverse_apply_apply
  right_inv := g.apply_inverse_apply

omit [DecidableEq ι] in
@[simp] theorem transpose_transpose (g : IntegralGate ι) :
    g.transpose.transpose = g := by
  cases g
  rfl

end IntegralGate

def evalIntegralWord (word : List (IntegralGate ι)) (x : ι → A) : ι → A :=
  word.foldl (fun y gate => gate.apply y) x

def inverseIntegralWord (word : List (IntegralGate ι)) : List (IntegralGate ι) :=
  word.reverse.map IntegralGate.inverse

@[simp] theorem evalIntegralWord_nil (x : ι → A) :
    evalIntegralWord [] x = x := rfl

@[simp] theorem evalIntegralWord_cons (g : IntegralGate ι)
    (word : List (IntegralGate ι)) (x : ι → A) :
    evalIntegralWord (g :: word) x = evalIntegralWord word (g.apply x) := rfl

theorem evalIntegralWord_append (first second : List (IntegralGate ι))
    (x : ι → A) :
    evalIntegralWord (first ++ second) x =
      evalIntegralWord second (evalIntegralWord first x) := by
  simp [evalIntegralWord, List.foldl_append]

omit [DecidableEq ι] in
@[simp] theorem inverseIntegralWord_cons (g : IntegralGate ι)
    (word : List (IntegralGate ι)) :
    inverseIntegralWord (g :: word) =
      inverseIntegralWord word ++ [g.inverse] := by
  simp [inverseIntegralWord]

theorem eval_inverseIntegralWord (word : List (IntegralGate ι)) (x : ι → A) :
    evalIntegralWord (inverseIntegralWord word) (evalIntegralWord word x) = x := by
  induction word generalizing x with
  | nil => rfl
  | cons g word ih =>
    rw [inverseIntegralWord_cons, evalIntegralWord_cons, evalIntegralWord_append, ih]
    simp

omit [DecidableEq ι] in
@[simp] theorem inverseIntegralWord_length (word : List (IntegralGate ι)) :
    (inverseIntegralWord word).length = word.length := by
  simp [inverseIntegralWord]

#print axioms IntegralGate.inverse_apply_apply
#print axioms eval_inverseIntegralWord

end LiLi.Generalizations.Algebra
