import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Finite polymatroid entropy kernel

This file does not assert that Shannon entropy satisfies these hypotheses.
It proves consequences of explicit normalized, monotone, submodular set-function data.
No instance for arbitrary finite random variables is assumed.
-/
namespace NonlinearStar
open Finset

structure Entropy (α : Type*) [DecidableEq α] where
  H : Finset α → ℝ
  empty : H ∅ = 0
  mono : ∀ {A B}, A ⊆ B → H A ≤ H B
  submod : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B

variable {α : Type*} [DecidableEq α]
namespace Entropy
variable (E : Entropy α)

@[simp] theorem H_empty : E.H ∅ = 0 := E.empty

def cond (A Z : Finset α) : ℝ := E.H (A ∪ Z) - E.H Z

def mi (A B Z : Finset α) : ℝ := E.cond A Z - E.cond A (B ∪ Z)

/-- Entropic functional dependence: adjoining `A` to `B` adds no entropy. -/
def Determined (A B : Finset α) : Prop := E.H (A ∪ B) = E.H B

@[simp] theorem cond_empty (Z : Finset α) : E.cond ∅ Z = 0 := by simp [cond]
@[simp] theorem cond_empty_right (A : Finset α) : E.cond A ∅ = E.H A := by simp [cond]

theorem cond_nonneg (A Z : Finset α) : 0 ≤ E.cond A Z :=
  sub_nonneg.mpr (E.mono subset_union_right)

theorem cond_chain (A B Z : Finset α) :
    E.cond (A ∪ B) Z = E.cond A Z + E.cond B (A ∪ Z) := by
  simp only [cond, union_assoc, union_left_comm, union_comm]
  ring

theorem cond_mono_left {A B Z : Finset α} (h : A ⊆ B) :
    E.cond A Z ≤ E.cond B Z := by
  exact sub_le_sub_right (E.mono (union_subset_union h subset_rfl)) _

/-- Conditioning reduces entropy, proved from submodularity and monotonicity. -/
theorem cond_antitone {A B Z : Finset α} (h : Z ⊆ B) :
    E.cond A B ≤ E.cond A Z := by
  have hs := E.submod (A ∪ Z) B
  have hm : E.H Z ≤ E.H ((A ∪ Z) ∩ B) := E.mono (by
    intro x hx
    exact mem_inter.mpr ⟨mem_union_right _ hx, h hx⟩)
  have hu : (A ∪ Z) ∪ B = A ∪ B := by ext x; simp only [mem_union]; tauto
  rw [hu] at hs
  dsimp [cond]
  linarith

theorem mi_nonneg (A B Z : Finset α) : 0 ≤ E.mi A B Z := by
  exact sub_nonneg.mpr (E.cond_antitone subset_union_right)

theorem mi_comm (A B Z : Finset α) : E.mi A B Z = E.mi B A Z := by
  simp only [mi, cond, union_assoc, union_left_comm, union_comm]
  ring

theorem mi_chain (A B C Z : Finset α) :
    E.mi A (B ∪ C) Z = E.mi A B Z + E.mi A C (B ∪ Z) := by
  simp only [mi, union_assoc, union_left_comm, union_comm]
  ring

theorem mi_mono_right {A B C Z : Finset α} (h : B ⊆ C) :
    E.mi A B Z ≤ E.mi A C Z := by
  dsimp [mi]
  exact sub_le_sub_left (E.cond_antitone (union_subset_union h subset_rfl)) _

theorem determined_of_subset {A B : Finset α} (h : A ⊆ B) : E.Determined A B := by
  simp [Determined, union_eq_right.mpr h]

theorem determined_mono {A B C : Finset α} (h : E.Determined A B) (hBC : B ⊆ C) :
    E.Determined A C := by
  have hn := E.cond_nonneg A C
  have hl := E.cond_antitone (A := A) hBC
  have hz : E.cond A B = 0 := sub_eq_zero.mpr h
  have hc : E.cond A C = 0 := by linarith
  exact sub_eq_zero.mp hc

/-- A conditioning set determines a packet, so it still determines it after pooling. -/
theorem cond_of_determined {A B : Finset α} (h : E.Determined A B) :
    E.cond A B = 0 := sub_eq_zero.mpr h

/-- The deterministic packet chain rule needed in both event directions. -/
theorem cond_insert_determined {M A Z : Finset α} (h : E.Determined M A) :
    E.cond (A ∪ M) Z = E.cond A Z := by
  have hh := E.determined_mono h (subset_union_left : A ⊆ A ∪ Z)
  dsimp [Determined] at hh
  dsimp [cond]
  rw [show (A ∪ M) ∪ Z = M ∪ (A ∪ Z) by ac_rfl, hh]

theorem mi_mono_left {A B C Z : Finset α} (h : A ⊆ B) :
    E.mi A C Z ≤ E.mi B C Z := by
  rw [E.mi_comm A C Z, E.mi_comm B C Z]
  exact E.mi_mono_right h

theorem determined_union {A B C D : Finset α}
    (hA : E.Determined A C) (hB : E.Determined B D) :
    E.Determined (A ∪ B) (C ∪ D) := by
  have h₁ := E.determined_mono hA (subset_union_left : C ⊆ C ∪ D)
  have h₂ := E.determined_mono hB
    (show D ⊆ A ∪ (C ∪ D) from subset_trans subset_union_right subset_union_right)
  have hc := E.cond_chain A B (C ∪ D)
  rw [E.cond_of_determined h₁, E.cond_of_determined h₂, add_zero] at hc
  exact sub_eq_zero.mp hc

theorem mi_eq_adjoin_determined {M A B Z : Finset α} (h : E.Determined M A) :
    E.mi (A ∪ M) B Z = E.mi A B Z := by
  simp only [mi, E.cond_insert_determined h]

theorem mi_data_processing_left {D A B Z : Finset α} (h : E.Determined D A) :
    E.mi D B Z ≤ E.mi A B Z := by
  calc
    E.mi D B Z ≤ E.mi (A ∪ D) B Z := E.mi_mono_left subset_union_right
    _ = E.mi A B Z := E.mi_eq_adjoin_determined h

theorem mi_data_processing {D F A B Z : Finset α}
    (hD : E.Determined D A) (hF : E.Determined F B) :
    E.mi D F Z ≤ E.mi A B Z := by
  calc
    E.mi D F Z ≤ E.mi A F Z := E.mi_data_processing_left hD
    _ = E.mi F A Z := E.mi_comm _ _ _
    _ ≤ E.mi B A Z := E.mi_data_processing_left hF
    _ = E.mi A B Z := E.mi_comm _ _ _

/-- Conditional entropy is itself a normalized monotone submodular set function. -/
def conditioned (Z : Finset α) : Entropy α where
  H := fun A => E.cond A Z
  empty := E.cond_empty Z
  mono := fun h => E.cond_mono_left h
  submod := by
    intro A B
    have hs := E.submod (A ∪ Z) (B ∪ Z)
    have hu : (A ∪ Z) ∪ (B ∪ Z) = (A ∪ B) ∪ Z := by ext; simp; tauto
    have hi : (A ∪ Z) ∩ (B ∪ Z) = (A ∩ B) ∪ Z := by ext; simp; tauto
    rw [hu, hi] at hs
    dsimp [cond]
    linarith

end Entropy
end NonlinearStar
