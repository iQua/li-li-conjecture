import CausalTape
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace WidthTwoV2.DecodeSpan

open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def evaluateRow : (I→K) →ₗ[K] ((I→K)→ₗ[K] K) where
  toFun a := ∑ i, a i • LinearMap.proj i
  map_add' a b := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum,
      RingHom.id_apply]

@[simp] theorem evaluate_row_coordinate (i : I) (x : I→K) :
    evaluateRow (CausalTape.row i) x = x i := by
  classical
  change (∑ j, (if j=i then 1 else 0) • LinearMap.proj j) x = _
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

@[simp] theorem evaluate_at_coordinate (a : I→K) (i : I) :
    evaluateRow a (CausalTape.row i) = a i := by
  classical
  change (∑ j, a j • LinearMap.proj j) (CausalTape.row (K:=K) i) = _
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [CausalTape.row]
  · intro j _ h
    simp [CausalTape.row,h]
  · simp

theorem evaluateRow_injective : Function.Injective (evaluateRow (K:=K) (I:=I)) := by
  intro a b h
  ext i
  simpa using congrArg (fun f : (I→K)→ₗ[K] K => f (CausalTape.row i)) h

/-- Zero-error recovery can use any decoder. If the available coefficient
    rows fail to span the coordinate, a kernel displacement contradicts
    recovery. -/
theorem zero_error_implies_span (available : Set (I→K)) (i : I)
    (decode : ∀ x y : I→K,
      (∀ a∈available, evaluateRow a x = evaluateRow a y) → x i = y i) :
    CausalTape.row i ∈ Submodule.span K available := by
  classical
  let L : available → (I→K)→ₗ[K] K := fun a => evaluateRow a.val
  let wanted : (I→K)→ₗ[K] K := evaluateRow (CausalTape.row i)
  have inclusion : (⨅ j, LinearMap.ker (L j)) ≤ LinearMap.ker wanted := by
    intro x hx
    rw [LinearMap.mem_ker]
    change evaluateRow (CausalTape.row i) x = 0
    rw [evaluate_row_coordinate]
    simpa using decode x 0 (by
      intro a ha
      have e := (Submodule.mem_iInf _).1 hx ⟨a,ha⟩
      have hz := (LinearMap.mem_ker.1 e)
      change evaluateRow a x = 0 at hz
      simpa using hz)
  have hs : wanted ∈ Submodule.span K (Set.range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker inclusion
  have erange : Set.range L = evaluateRow '' available := by
    ext f
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  rw [erange,← Submodule.map_span] at hs
  obtain ⟨a,ha,he⟩ := hs
  change evaluateRow a = evaluateRow (CausalTape.row i) at he
  rwa [evaluateRow_injective he] at ha

#print axioms zero_error_implies_span
end WidthTwoV2.DecodeSpan
