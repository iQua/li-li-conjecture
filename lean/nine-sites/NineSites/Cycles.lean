import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Chains modulo two

A chain assigns a coefficient in `ZMod 2` to every finite set of rows. The boundary sums over the
sets with one more element. `Vanishes K k` says that every cycle on the `k`-element members of `K`
bounds a chain on its `k + 1`-element members: reduced homology of `K` in degree `k - 1` is zero.
-/
namespace NineSites.Sep
open Finset

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Chain (J : Type) := Finset J → ZMod 2

def bd (c : Chain J) : Chain J := fun τ => ∑ j ∈ τᶜ, c (insert j τ)

/-- `c` lives on the `k`-element members of `K`. -/
def On (K : Set (Finset J)) (k : ℕ) (c : Chain J) : Prop := ∀ τ, c τ ≠ 0 → τ.card = k ∧ τ ∈ K

def Vanishes (K : Set (Finset J)) (k : ℕ) : Prop :=
  ∀ z, On K k z → bd z = 0 → ∃ w, On K (k + 1) w ∧ bd w = z

theorem bd_add (c d : Chain J) : bd (c + d) = bd c + bd d := by
  funext τ
  simp [bd, sum_add_distrib]

theorem bd_bd (c : Chain J) : bd (bd c) = 0 := by
  funext τ
  simp only [bd, Pi.zero_apply]
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only
    rw [insert_comm]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨i, j⟩ h _ he
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    exact h.2.1 he.1
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h ⊢
    exact ⟨h.2.2, fun e => h.2.1 e.symm, h.1⟩
  · rintro ⟨i, j⟩ h
    rfl

/-- The cone from `a`. -/
def cone (a : J) (c : Chain J) : Chain J := fun N => if a ∈ N then c (N.erase a) else 0

/-- Every cycle bounds in the full simplex. -/
theorem bd_cone (a : J) {c : Chain J} (hc : bd c = 0) : bd (cone a c) = c := by
  funext β
  unfold bd cone
  by_cases ha : a ∈ β
  · have h := congrFun hc (β.erase a)
    simp only [bd, Pi.zero_apply] at h
    have hcompl : (β.erase a)ᶜ = insert a βᶜ := by
      ext j; by_cases hj : j = a <;> simp [hj]
    rw [hcompl, sum_insert (by simpa using ha), insert_erase ha] at h
    have h2 : ∑ j ∈ βᶜ, (if a ∈ insert j β then c ((insert j β).erase a) else 0) =
        ∑ j ∈ βᶜ, c (insert j (β.erase a)) := by
      refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ a := by rintro rfl; exact (mem_compl.1 hj) ha
      rw [ite_eq_left (mem_insert_of_mem ha), erase_insert_of_ne hne]
    rw [h2]
    exact ((CharTwo.add_eq_zero).1 h).symm
  · rw [sum_eq_single a]
    · rw [ite_eq_left (mem_insert_self _ _), erase_insert ha]
    · intro j _ hj
      rw [ite_eq_right]
      simp only [mem_insert, not_or]
      exact ⟨fun e => hj e.symm, ha⟩
    · exact fun h => absurd (mem_compl.2 ha) h

/-- Marked sets with a common row generate a cone. -/
theorem vanishes_of_common {H : Set (Finset J)} (a : J) (ha : ∀ Z ∈ H, a ∈ Z) (k : ℕ) :
    Vanishes {τ | ∃ Z ∈ H, τ ⊆ Z} k := by
  intro z hz hbd
  refine ⟨cone a z, fun β hβ => ?_, bd_cone a hbd⟩
  have haβ : a ∈ β := by by_contra h; exact hβ (by rw [cone, ite_eq_right h])
  rw [cone, ite_eq_left haβ] at hβ
  obtain ⟨h1, Z, hZ, h2⟩ := hz _ hβ
  refine ⟨by rw [← card_erase_add_one haβ, h1], Z, hZ, fun j hj => ?_⟩
  rcases eq_or_ne j a with rfl | hja
  · exact ha Z hZ
  · exact h2 (mem_erase.2 ⟨hja, hj⟩)

/-- Exchange of a boundary with a test on sets. -/
theorem sum_bd (b : Chain J) (p : Finset J → ZMod 2) :
    ∑ β, bd b β * p β = ∑ N, b N * ∑ j ∈ N, p (N.erase j) := by
  simp only [bd, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨β, j⟩ h
    simp
  · rintro ⟨N, j⟩ h
    simp
  · rintro ⟨β, j⟩ h
    have : j ∉ β := by simpa using h
    simp [erase_insert this]
  · rintro ⟨N, j⟩ h
    have : j ∈ N := by simpa using h
    simp [insert_erase this]
  · rintro ⟨β, j⟩ h
    have : j ∉ β := by simpa using h
    simp [erase_insert this]

end NineSites.Sep
