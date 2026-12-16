import SubspaceDistance
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace WidthTwoV2.TensorBudget

open Module
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {K X I V : Type*} [Field K] [AddCommGroup X] [Module K X]
variable [FiniteDimensional K X] [Fintype I]

-- This is h ⊗ - in the finite-coordinate tensor model I → X.
def slot (h : I → K) : X →ₗ[K] (I → X) where
  toFun x i := h i • x
  map_add' x y := by ext i; exact smul_add (h i) x y
  map_smul' a x := by ext i; exact smul_comm (h i) a x

def slice (h : I → K) (U : Submodule K X) : Submodule K (I → X) := U.map (slot h)

theorem slot_injective {h : I → K} (hh : h ≠ 0) :
    Function.Injective (slot (X:=X) h) := by
  classical
  have hi : ∃ i, h i ≠ 0 := by
    by_contra hn
    apply hh
    funext i
    by_contra hz
    exact hn ⟨i,hz⟩
  obtain ⟨i,hi⟩ := hi
  intro x y hxy
  have e : h i • x = h i • y := congrFun hxy i
  have e' := congrArg (fun z : X => (h i)⁻¹ • z) e
  simpa [smul_smul,inv_mul_cancel₀ hi] using e'

theorem finrank_slice {h : I → K} (hh : h ≠ 0) (U : Submodule K X) :
    finrank K (slice h U) = finrank K U := by
  rw [slice, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y eq
  exact Subtype.ext (slot_injective hh eq)

theorem slice_zero (U : Submodule K X) : slice (0 : I → K) U = ⊥ := by
  have he : slot (X:=X) (0 : I → K) = 0 := by
    ext x i
    simp [slot]
  simp [slice,he]

-- One received scalar creates no more dimensions than the Grassmann distance
-- of its two endpoint subspaces; this is the central tensor charge in V2.
theorem one_increment (N : Nat) (U V' : Submodule K X) (hr : finrank K V' = N)
    (W : Submodule K (I → X)) (h : I → K) (known : slice h U ≤ W) :
    finrank K (W ⊔ slice h V' : Submodule K (I → X)) ≤
      finrank K W + Subspaces.distance N U V' := by
  classical
  by_cases hh : h = 0
  · subst h
    rw [slice_zero (I:=I) V', sup_bot_eq]
    exact Nat.le_add_right _ _
  · have inc : slice h (U ⊓ V') ≤ W ⊓ slice h V' := by
      exact le_inf ((Submodule.map_mono inf_le_left).trans known) (Submodule.map_mono inf_le_right)
    have hi := Submodule.finrank_mono inc
    rw [finrank_slice hh] at hi
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W (slice h V')
    rw [finrank_slice hh,hr] at hs
    unfold Subspaces.distance
    omega

structure Send (K V I : Type*) where
  src : V
  dst : V
  row : I → K
  price : Nat

inductive Tape (U : V → Submodule K X) (N : Nat) :
    Submodule K (I → X) → List (Send K V I) → Submodule K (I → X) → Prop
  | done : Tape U N W [] W
  | send : slice e.row (U e.src) ≤ W → Subspaces.distance N (U e.src) (U e.dst) ≤ e.price →
      Tape U N (W ⊔ slice e.row (U e.dst)) rest Z →
      Tape U N W (e::rest) Z

theorem tape_bound (U : V → Submodule K X) (N : Nat) (rank_eq : ∀ v, finrank K (U v) = N)
    {W Z : Submodule K (I → X)} {ops : List (Send K V I)} (run : Tape U N W ops Z) :
    finrank K Z ≤ finrank K W + (ops.map Send.price).sum := by
  induction run with
  | done => simp
  | @send W ops Z e known cap _ ih =>
      have h := one_increment (N:=N) (U e.src) (U e.dst) (rank_eq e.dst) W e.row known
      simp only [List.map_cons,List.sum_cons]
      omega

-- Direct sums indexed by the independent scalar source coordinates.
def bank (U : I → Submodule K X) : Submodule K (I → X) where
  carrier := {x | ∀ i, x i ∈ U i}
  add_mem' h k i := (U i).add_mem (h i) (k i)
  zero_mem' i := (U i).zero_mem
  smul_mem' r _ h i := (U i).smul_mem r (h i)

def bankEquiv (U : I → Submodule K X) : (∀ i, U i) ≃ₗ[K] bank U where
  toFun z := ⟨fun i => z i, fun i => (z i).property⟩
  invFun z i := ⟨z.val i,z.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_bank (U : I → Submodule K X) : finrank K (bank U) = ∑ i, finrank K (U i) := by
  rw [← (bankEquiv U).finrank_eq,Module.finrank_pi_fintype]

theorem priced_of_boundary (U : V → Submodule K X) (N : Nat)
    (rank_eq : ∀ v, finrank K (U v) = N)
    (src dst : I → V) (ops : List (Send K V I)) (Z : Submodule K (I → X))
    (run : Tape U N (bank (U ∘ src)) ops Z)
    (final : bank (fun i => U (src i) ⊔ U (dst i)) ≤ Z) :
    (∑ i, Subspaces.distance N (U (src i)) (U (dst i))) ≤ (ops.map Send.price).sum := by
  classical
  have hlow : finrank K (bank (fun i => U (src i) ⊔ U (dst i))) ≤ finrank K Z :=
    Submodule.finrank_mono final
  have hup := tape_bound U N rank_eq run
  rw [finrank_bank] at hlow hup
  have hsum : (∑ i, finrank K (U (src i) ⊔ U (dst i) : Submodule K X)) =
      (∑ i, finrank K (U (src i))) + ∑ i, Subspaces.distance N (U (src i)) (U (dst i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U (src i)) (U (dst i))
    have k₁ := rank_eq (src i)
    have k₂ := rank_eq (dst i)
    have k₃ := Submodule.finrank_mono (inf_le_left : U (src i) ⊓ U (dst i) ≤ U (src i))
    unfold Subspaces.distance
    omega
  rw [hsum] at hlow
  change finrank K Z ≤ (∑ i, finrank K (U (src i))) + (ops.map Send.price).sum at hup
  omega

#print axioms one_increment
#print axioms priced_of_boundary
end WidthTwoV2.TensorBudget
