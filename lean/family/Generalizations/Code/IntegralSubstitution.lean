import Generalizations.Code.IntegralLocalKnowledge

/-! # Alphabet-independent maps between integer payload rows -/

namespace LiLi.Generalizations.Code.IntegralForm

open scoped BigOperators

def insertCopy {L I : Type*} [DecidableEq L] (l : L) : Row I →ₗ[ℤ] Row (L × I) where
  toFun c p := if p.1 = l then c p.2 else 0
  map_add' c d := by
    ext p
    by_cases h : p.1 = l <;> simp [h]
  map_smul' a c := by
    ext p
    by_cases h : p.1 = l <;> simp [h]

@[simp] theorem insertCopy_apply {L I : Type*} [DecidableEq L]
    (l : L) (c : Row I) (p : L × I) :
    insertCopy l c p = if p.1 = l then c p.2 else 0 := rfl

@[simp] theorem insertCopy_basis {L I : Type*} [DecidableEq L] [DecidableEq I]
    (l : L) (i : I) : insertCopy l (basis i) = basis (l,i) := by
  ext p
  rcases p with ⟨l',i'⟩
  by_cases hl : l' = l <;> by_cases hi : i' = i <;>
    simp [insertCopy,basis,hl,hi]

def substitute {I J : Type*} [Fintype I] (payload : I → Row J) :
    Row I →ₗ[ℤ] Row J where
  toFun c := ∑ i, c i • payload i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum,mul_assoc]

@[simp] theorem substitute_apply {I J : Type*} [Fintype I]
    (payload : I → Row J) (c : Row I) :
    substitute payload c = ∑ i, c i • payload i := rfl

@[simp] theorem substitute_basis {I J : Type*} [Fintype I] [DecidableEq I]
    (payload : I → Row J) (i : I) : substitute payload (basis i) = payload i := by
  simp [substitute,basis]

end LiLi.Generalizations.Code.IntegralForm
