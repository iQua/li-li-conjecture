import NineSites.Interval
import NineSites.Cycles
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# Rows in general position

Finitely many vectors `R j`, the rows of a system of inequalities, in a finite-dimensional
space. `Cov R s c β` says that `c` is a combination of the rows in `β` with nonnegative
coefficients, up to a multiple of `s`. For a set of `dim` rows and a generic `c`, the parity of
the number of one-row deletions covering `c` does not depend on `c`.
-/
namespace NineSites.Sep
open Finset Module

variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (R : J → V)

/-- The rows in `S` are independent. -/
abbrev LI (S : Finset J) : Prop := LinearIndepOn ℝ R (S : Set J)

abbrev sp (S : Finset J) : Submodule ℝ V := Submodule.span ℝ (R '' (S : Set J))

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℝ V] in
theorem finrank_sp {S : Finset J} (h : LI R S) : finrank ℝ (sp R S) = S.card := by
  have h1 := finrank_span_eq_card (R := ℝ) (b := fun j : (S : Set J) => R j) h
  rw [← Set.image_eq_range] at h1
  simpa using h1

omit [Fintype J] [DecidableEq J] in
theorem finrank_sp_le (S : Finset J) : finrank ℝ (sp R S) ≤ S.card := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) (S.image R)
  rw [coe_image] at h
  exact h.trans card_image_le

/-- The functionals vanishing on the rows in `S`. -/
def ann (S : Finset J) : Submodule ℝ (Dual ℝ V) := (sp R S).dualAnnihilator

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℝ V] in
theorem mem_ann {S : Finset J} {φ : Dual ℝ V} : φ ∈ ann R S ↔ ∀ j ∈ S, φ (R j) = 0 := by
  unfold ann sp
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h j hj => h _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact h j hj
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

omit [Fintype J] [DecidableEq J] in
theorem finrank_ann {S : Finset J} (h : LI R S) :
    S.card + finrank ℝ (ann R S) = finrank ℝ V := by
  rw [← finrank_sp R h]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

/-! ### General position -/

theorem exists_generic {ι : Type} (I : Finset ι) (p : ι → Submodule ℝ (J → ℝ))
    (hp : ∀ i ∈ I, p i ≠ ⊤) : ∃ l : J → ℝ, (∀ j, 0 < l j) ∧ ∀ i ∈ I, l ∉ p i := by
  classical
  have key : ∀ I : Finset ι, (∀ i ∈ I, p i ≠ ⊤) → ∀ U : Set (J → ℝ), IsOpen U → U.Nonempty →
      ∃ l ∈ U, ∀ i ∈ I, l ∉ p i := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ U _ hU => ⟨hU.some, hU.some_mem, by simp⟩
    | insert i I hi ih =>
      intro hp U hU hne
      have hcl : IsClosed (p i : Set (J → ℝ)) := (p i).closed_of_finiteDimensional
      have h1 : (U \ (p i : Set (J → ℝ))).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
        exact hp i (mem_insert_self _ _)
          (Submodule.eq_top_of_nonempty_interior' _ (hne.mono (interior_maximal h hU)))
      obtain ⟨l, hl, hl2⟩ := ih (fun k hk => hp k (mem_insert_of_mem hk)) _ (hU.sdiff hcl) h1
      refine ⟨l, hl.1, fun k hk => ?_⟩
      rcases mem_insert.1 hk with rfl | hk
      · exact hl.2
      · exact hl2 k hk
  obtain ⟨l, h1, h2⟩ := key I hp {l | ∀ j, 0 < l j}
    (by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j))
    ⟨fun _ => 1, fun _ => one_pos⟩
  exact ⟨l, h1, h2⟩

/-- The combination of the rows in `β` with coefficients `l`. -/
def comb (β : Finset J) : (J → ℝ) →ₗ[ℝ] V where
  toFun l := ∑ j ∈ β, l j • R j
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [mul_smul, smul_sum]

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℝ V] in
theorem comb_apply (β : Finset J) (l : J → ℝ) : comb R β l = ∑ j ∈ β, l j • R j := rfl

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℝ V] in
theorem comb_mem (β : Finset J) (l : J → ℝ) : comb R β l ∈ sp R β :=
  Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem comb_single {β : Finset J} {j : J} (hj : j ∈ β) : comb R β (Pi.single j 1) = R j := by
  rw [comb_apply, sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · exact fun h => absurd hj h

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem mem_sp {β : Finset J} {x : V} : x ∈ sp R β ↔ ∃ l, comb R β l = x := by
  constructor
  · intro h
    have : sp R β ≤ LinearMap.range (comb R β) := Submodule.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨_, comb_single R hj⟩)
    exact this h
  · rintro ⟨l, rfl⟩
    exact comb_mem R β l

/-- A positive combination of all rows outside every span of fewer than `dim` rows. -/
theorem exists_base (hR : Submodule.span ℝ (Set.range R) = ⊤) :
    ∃ l : J → ℝ, (∀ j, 0 < l j) ∧ ∀ β : Finset J, β.card < finrank ℝ V →
      comb R univ l ∉ sp R β := by
  obtain ⟨l, h1, h2⟩ := exists_generic (univ.filter fun β : Finset J => β.card < finrank ℝ V)
    (fun β => (sp R β).comap (comb R univ)) (by
      intro β hβ htop
      have h1 : sp R β = ⊤ := by
        rw [eq_top_iff, ← hR, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have : (Pi.single j 1 : J → ℝ) ∈ (sp R β).comap (comb R univ) := htop ▸ trivial
        rwa [Submodule.mem_comap, comb_single R (mem_univ j)] at this
      have h2 := finrank_sp_le R β
      rw [h1, finrank_top] at h2
      exact absurd (mem_filter.1 hβ).2 (not_lt.2 h2))
  exact ⟨l, h1, fun β hβ => h2 β (mem_filter.2 ⟨mem_univ _, hβ⟩)⟩

/-! ### The parity lemma -/

/-- `c` is covered by the rows in `β`, modulo `s`. -/
def Cov (s c : V) (β : Finset J) : Prop :=
  ∃ (t : ℝ) (l : J → ℝ), (∀ j ∈ β, 0 ≤ l j) ∧ c = t • s + comb R β l

/-- `s` is outside every span of fewer than `dim` rows. -/
def GenS (s : V) : Prop := ∀ β : Finset J, β.card < finrank ℝ V → s ∉ sp R β

/-- Modulo `s`, `c` is outside every span of fewer than `dim - 1` rows. -/
def GenC (s c : V) : Prop :=
  ∀ β : Finset J, β.card + 1 < finrank ℝ V → ∀ (t : ℝ) (l : J → ℝ), c ≠ t • s + comb R β l

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem not_LI {β : Finset J} (h : ¬ LI R β) : ∃ i ∈ β, sp R β = sp R (β.erase i) := by
  rw [LI, linearIndepOn_iff_notMem_span] at h
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono
    (Set.image_mono (by simp)))⟩
  rintro _ ⟨j, hj, rfl⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa [sp] using h
  · exact Submodule.subset_span ⟨j, by simpa [hji] using hj, rfl⟩

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem LI_of_comb {s c : V} (hc : GenC R s c) {β : Finset J} (hβ : β.card + 1 = finrank ℝ V)
    {t : ℝ} {l : J → ℝ} (h : c = t • s + comb R β l) : LI R β := by
  by_contra hn
  obtain ⟨i, hi, he⟩ := not_LI R hn
  obtain ⟨m, hm⟩ := (mem_sp R).1 (he ▸ comb_mem R β l)
  have := card_erase_add_one hi
  exact hc (β.erase i) (by omega) t m (by rw [hm, h])

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem comb_erase {β : Finset J} {i : J} (hi : i ∈ β) {l : J → ℝ} (hl : l i = 0) :
    comb R (β.erase i) l = comb R β l := by
  rw [comb_apply, comb_apply, ← add_sum_erase _ _ hi, hl, zero_smul, zero_add]

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem comb_eq_zero {β : Finset J} (h : LI R β) {l : J → ℝ} (h0 : comb R β l = 0) :
    ∀ j ∈ β, l j = 0 :=
  linearIndepOn_finset_iff.1 h l h0

omit [Fintype J] [FiniteDimensional ℝ V] in
/-- A semipositive relation modulo `s` among `dim` rows is positive. -/
theorem pos_of_nonneg {s : V} (hs : GenS R s) {x0 : Dual ℝ V} (h0 : ∀ j, 0 < x0 (R j))
    {N : Finset J} (hN : N.card = finrank ℝ V) {t : ℝ} {m : J → ℝ}
    (hrel : t • s + comb R N m = 0) (hne : t ≠ 0 ∨ ∃ j ∈ N, m j ≠ 0) (hm : ∀ j ∈ N, 0 ≤ m j) :
    ∀ j ∈ N, 0 < m j := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hrel
    have h1 := congrArg x0 hrel
    rw [comb_apply, map_sum, map_zero] at h1
    simp only [map_smul, smul_eq_mul] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hm j hj) (h0 j).le).1 h1
    rcases hne with h | ⟨j, hj, h⟩
    · exact h rfl
    · exact h ((mul_eq_zero.1 (h2 j hj)).resolve_right (h0 j).ne')
  intro j hj
  refine lt_of_le_of_ne (hm j hj) fun h => ?_
  have h3 := card_erase_add_one hj
  refine hs (N.erase j) (by omega) ?_
  rw [← comb_erase R hj h.symm] at hrel
  have h4 : s = (-t⁻¹) • comb R (N.erase j) m := by
    have : t • s = -comb R (N.erase j) m := eq_neg_of_add_eq_zero_left hrel
    calc s = t⁻¹ • (t • s) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = _ := by rw [this, smul_neg, neg_smul]
  rw [h4]
  exact Submodule.smul_mem _ _ (comb_mem R _ _)

end NineSites.Sep
