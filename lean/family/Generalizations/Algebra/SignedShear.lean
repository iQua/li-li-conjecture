import Algebra

/-!
# Signed logical shears over arbitrary additive commutative groups

This module generalizes only the final logical-bank identity. It does not
assert a universal-alphabet network code or a graph-theoretic separation.
The existing ring/module-generic dirty-workspace theorem is reused below;
its decoder identity remains an explicit argument.
-/

namespace LiLi.Generalizations.Algebra

open LiLi.Algebra

section SignedShear

variable {Z A : Type*} [AddCommGroup A]

/-- The inverse of the reverse logical shear, with workspace unchanged. -/
def negativeReverseShear (x : State Z A) : State Z A :=
  (x.1, x.2.1 - x.2.2, x.2.2)

/-- Signed swapping requires no characteristic-two assumption. -/
theorem three_signed_shears (z : Z) (s t : A) :
    forwardShear (negativeReverseShear (forwardShear (z, s, t))) =
      (z, -t, s) := by
  have hs : s - (t + s) = -t := by abel
  have ht : (t + s) + -t = s := by abel
  simp only [forwardShear, negativeReverseShear, hs, ht]

/-- Negation at the first logical output recovers an ordinary swap. -/
def negateFirstOutput (x : State Z A) : State Z A :=
  (x.1, -x.2.1, x.2.2)

theorem signed_shears_decode (z : Z) (s t : A) :
    negateFirstOutput
      (forwardShear (negativeReverseShear (forwardShear (z, s, t)))) =
      (z, t, s) := by
  rw [three_signed_shears]
  simp [negateFirstOutput]

theorem signed_shears_workspace (z : Z) (s t : A) :
    (forwardShear (negativeReverseShear (forwardShear (z, s, t)))).1 = z := by
  rw [three_signed_shears]

end SignedShear

section ExistingDirtyWorkspaceBridge

variable {R Z A : Type*} [Ring R]
variable [AddCommGroup Z] [Module R Z] [AddCommGroup A] [Module R A]

/-- Explicit reuse of the existing, already generic workspace cancellation.
Producing U, J, L from a universal causal code is a separate dependency. -/
theorem dirty_workspace_then_signed_shear
    (U : Z ≃ₗ[R] Z) (J : A →ₗ[R] Z) (L : Z →ₗ[R] A)
    (hLUJ : ∀ s, L (U (J s)) = s) (z : Z) (s t : A) :
    forwardShear
      (negativeReverseShear (LiLi.Algebra.commutator U J L (z, s, t))) =
      (z, -t, s) := by
  rw [LiLi.Algebra.dirty_workspace_shear U J L hLUJ]
  exact three_signed_shears z s t

end ExistingDirtyWorkspaceBridge

#print axioms three_signed_shears
#print axioms signed_shears_decode
#print axioms dirty_workspace_then_signed_shear

end LiLi.Generalizations.Algebra
