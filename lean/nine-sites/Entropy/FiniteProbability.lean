import Entropy.EntropyKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-! # Actual finite random-variable semantics

`shannon` is a finite-probability expectation of minus the log of the joint
observation cell, in natural-log units. No Shannon entropy axioms are imposed.
This file proves normalization, monotonicity, and the deterministic-function
bridge. Shannon submodularity is deliberately not asserted without a proof.
-/
namespace NonlinearStar
open Finset

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

namespace FiniteLaw
variable {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
  (p : FiniteLaw Ω) (X : α → Ω → β)

def Agree (S : Finset α) (ω ν : Ω) : Prop := ∀ a ∈ S, X a ω = X a ν

noncomputable def cell (S : Finset α) (ω : Ω) : Finset Ω := by
  classical
  exact univ.filter (fun ν => Agree X S ν ω)

noncomputable def cellMass (S : Finset α) (ω : Ω) : ℝ := ∑ ν ∈ cell X S ω, p.mass ν

noncomputable def shannon (S : Finset α) : ℝ := - ∑ ω, p.mass ω * Real.log (p.cellMass X S ω)

@[simp] theorem mem_cell (S : Finset α) (ω ν : Ω) : ν ∈ cell X S ω ↔ Agree X S ν ω := by
  classical
  simp [cell]

theorem agree_refl (S : Finset α) (ω : Ω) : Agree X S ω ω := fun _ _ => rfl

theorem own_mass_le_cellMass (S : Finset α) (ω : Ω) : p.mass ω ≤ p.cellMass X S ω := by
  classical
  exact single_le_sum (fun ν _ => p.nonneg ν) ((mem_cell X S ω ω).mpr (agree_refl X S ω))

theorem cellMass_nonneg (S : Finset α) (ω : Ω) : 0 ≤ p.cellMass X S ω :=
  le_trans (p.nonneg ω) (p.own_mass_le_cellMass X S ω)

@[simp] theorem cell_empty (ω : Ω) : cell X ∅ ω = univ := by
  classical
  ext ν
  simp [Agree]

@[simp] theorem cellMass_empty (ω : Ω) : p.cellMass X ∅ ω = 1 := by
  simp [cellMass, p.total]

@[simp] theorem shannon_empty : p.shannon X ∅ = 0 := by simp [shannon]

theorem cell_antitone {A B : Finset α} (h : A ⊆ B) (ω : Ω) :
    cell X B ω ⊆ cell X A ω := by
  intro ν hν
  rw [mem_cell] at hν ⊢
  exact fun a ha => hν a (h ha)

theorem cellMass_antitone {A B : Finset α} (h : A ⊆ B) (ω : Ω) :
    p.cellMass X B ω ≤ p.cellMass X A ω := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (cell_antitone X h ω) (fun ν _ _ => p.nonneg ν)

/-- Actual Shannon entropy is monotone under adding observed finite variables. -/
theorem shannon_mono {A B : Finset α} (h : A ⊆ B) : p.shannon X A ≤ p.shannon X B := by
  unfold shannon
  apply neg_le_neg
  apply sum_le_sum
  intro ω _
  rcases (p.nonneg ω).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · apply mul_le_mul_of_nonneg_left _ (le_of_lt hp)
    apply Real.log_le_log (lt_of_lt_of_le hp (p.own_mass_le_cellMass X B ω))
    exact p.cellMass_antitone X h ω

/-- Semantic functional dependence: equal sender observations force equal outputs. -/
def FunctionOf (M A : Finset α) : Prop :=
  ∀ ω ν, Agree X A ω ν → Agree X M ω ν

/-- Actual equality of joint observation cells under deterministic local computation. -/
theorem cell_union_of_functionOf {M A : Finset α} (h : FunctionOf X M A) (ω : Ω) :
    cell X (M ∪ A) ω = cell X A ω := by
  classical
  ext ν
  simp only [mem_cell]
  constructor
  · intro hu a ha
    exact hu a (mem_union_right _ ha)
  · intro ha a hua
    rcases mem_union.mp hua with hm | hA
    · exact h ν ω ha a hm
    · exact ha a hA

/-- Deterministic maps add exactly zero actual Shannon entropy. -/
theorem shannon_union_of_functionOf {M A : Finset α} (h : FunctionOf X M A) :
    p.shannon X (M ∪ A) = p.shannon X A := by
  unfold shannon
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [cellMass, cellMass, cell_union_of_functionOf X h]

end FiniteLaw
end NonlinearStar
