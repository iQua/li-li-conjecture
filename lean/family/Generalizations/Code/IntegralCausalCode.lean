import InputFamily
import Mathlib.Algebra.Module.BigOperators

/-!
# A universal integral causal-code interface

The schedule and all integer coefficients are fixed before choosing an
alphabet. Exact identities of integer payload rows are construction obligations.
Their evaluation gives local, strictly causal, exact execution on every
additive commutative group. An explicit interpretation into the original
`CausalBinaryCode` demonstrates agreement with the existing operational model.

This file does not construct an input-family code. In particular its structure
fields are not hypotheses that may be silently retained by a final theorem.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily
open scoped BigOperators

namespace IntegralForm

variable {I A : Type*} [Fintype I] [AddCommGroup A]

abbrev Row (I : Type*) := I → ℤ

def evaluate (c : Row I) (x : I → A) : A := ∑ i, c i • x i

def evaluator (x : I → A) : Row I →+ A where
  toFun := fun c => evaluate c x
  map_zero' := by simp [evaluate]
  map_add' c d := by
    simp [evaluate, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem evaluator_apply (x : I → A) (c : Row I) :
    evaluator x c = evaluate c x := rfl

variable [DecidableEq I]

def basis (i : I) : Row I := fun j => if j = i then 1 else 0

@[simp] theorem evaluate_basis (i : I) (x : I → A) :
    evaluate (basis i) x = x i := by
  simp [evaluate, basis]

variable {R : Type*} [CommRing R]

noncomputable def linearForm (c : Row I) : (I → R) →ₗ[R] R :=
  ∑ i, (c i : R) • (LinearMap.proj i : (I → R) →ₗ[R] R)

omit [DecidableEq I] in
@[simp] theorem linearForm_apply (c : Row I) (x : I → R) :
    linearForm c x = evaluate c x := by
  simp [linearForm, evaluate, zsmul_eq_mul]

end IntegralForm

structure CausalIntegralCode {V E I : Type*} [Fintype I] [DecidableEq I]
    (G : EdgeGraph V E) (source sink : I → V) (T : ℕ) where
  eventCount : ℕ
  time : Fin eventCount → Fin T
  edge : Fin eventCount → E
  direction : Fin eventCount → Bool
  sourceCoeff : Fin eventCount → IntegralForm.Row I
  predecessorCoeff : Fin eventCount → Fin eventCount → ℤ
  payloadRow : Fin eventCount → IntegralForm.Row I
  source_local : ∀ e i, sourceCoeff e i ≠ 0 →
    source i = G.endpoint (edge e) (direction e)
  predecessor_local : ∀ e p, predecessorCoeff e p ≠ 0 →
    G.endpoint (edge p) (!(direction p)) = G.endpoint (edge e) (direction e) ∧
      (time p).val < (time e).val
  payload_row_equation : ∀ e,
    payloadRow e = sourceCoeff e + ∑ p, predecessorCoeff e p • payloadRow p
  decoderSourceCoeff : I → IntegralForm.Row I
  decoderEventCoeff : I → Fin eventCount → ℤ
  decoder_source_local : ∀ i j, decoderSourceCoeff i j ≠ 0 → source j = sink i
  decoder_event_local : ∀ i e, decoderEventCoeff i e ≠ 0 →
    G.endpoint (edge e) (!(direction e)) = sink i
  exact_decoder_row : ∀ i,
    decoderSourceCoeff i + ∑ e, decoderEventCoeff i e • payloadRow e =
      IntegralForm.basis i
  shared : Function.Injective (fun e => (time e, edge e))

namespace CausalIntegralCode

variable {V E I : Type*} [Fintype I] [DecidableEq I]
variable {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
variable (C : CausalIntegralCode G source sink T)

abbrev Event := Fin C.eventCount

def value {A : Type*} [AddCommGroup A] (e : C.Event) (x : I → A) : A :=
  IntegralForm.evaluate (C.payloadRow e) x

/-- Every evaluated payload uses only its explicitly local, earlier data. -/
theorem value_equation {A : Type*} [AddCommGroup A] (e : C.Event) (x : I → A) :
    C.value e x = (∑ i, C.sourceCoeff e i • x i) +
      ∑ p, C.predecessorCoeff e p • C.value p x := by
  have h := congrArg (IntegralForm.evaluator x) (C.payload_row_equation e)
  simp only [map_add, map_sum, map_zsmul, IntegralForm.evaluator_apply] at h
  exact h

/-- Exactness is universal over all input tuples, including correlated tuples. -/
theorem exact_decoder {A : Type*} [AddCommGroup A] (i : I) (x : I → A) :
    (∑ j, C.decoderSourceCoeff i j • x j) +
      ∑ e, C.decoderEventCoeff i e • C.value e x = x i := by
  have h := congrArg (IntegralForm.evaluator x) (C.exact_decoder_row i)
  simp only [map_add, map_sum, map_zsmul, IntegralForm.evaluator_apply,
    IntegralForm.evaluate_basis] at h
  exact h

/-- Interpretation in the exact binary model used by the original project.
Nonzero cast coefficients imply nonzero integer coefficients; all events and
the schedule are retained even when a coefficient reduces to zero. -/
noncomputable def toBinary : CausalBinaryCode G source sink T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff e i := (C.sourceCoeff e i : Bit)
  predecessorCoeff e p := (C.predecessorCoeff e p : Bit)
  payload e := IntegralForm.linearForm (C.payloadRow e)
  source_local e i h := C.source_local e i (by
    intro hz
    apply h
    simp [hz])
  predecessor_local e p h := C.predecessor_local e p (by
    intro hz
    apply h
    simp [hz])
  payload_equation e x := by
    simpa only [IntegralForm.linearForm_apply, value, zsmul_eq_mul] using
      C.value_equation e x
  decoderSourceCoeff i j := (C.decoderSourceCoeff i j : Bit)
  decoderEventCoeff i e := (C.decoderEventCoeff i e : Bit)
  decoder_source_local i j h := C.decoder_source_local i j (by
    intro hz
    apply h
    simp [hz])
  decoder_event_local i e h := C.decoder_event_local i e (by
    intro hz
    apply h
    simp [hz])
  exact_decoder i x := by
    simpa only [IntegralForm.linearForm_apply, value, zsmul_eq_mul] using
      C.exact_decoder i x
  fullDuplexBudget := by
    intro e p h
    apply C.shared
    exact congrArg (fun z : Fin T × E × Bool => (z.1, z.2.1)) h

theorem toBinary_shared : C.toBinary.SharedCapacity := C.shared

@[simp] theorem toBinary_payload (e : C.Event) (x : I → Bit) :
    C.toBinary.payload e x = C.value e x :=
  IntegralForm.linearForm_apply _ _

#print axioms value_equation
#print axioms exact_decoder
#print axioms toBinary
#print axioms toBinary_shared

end CausalIntegralCode

end LiLi.Generalizations.Code
