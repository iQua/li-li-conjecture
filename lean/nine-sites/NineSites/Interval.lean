import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Endpoints of an interval

Finitely many affine conditions `0 ≤ a i * x + b i` cut out an interval of the line. When no two
of them vanish together, its endpoints are counted by the signs that occur among the slopes.
This is the only geometric fact behind the separation theorem.
-/
namespace NineSites.Sep
open Finset

variable {J : Type} [DecidableEq J]

/-- `x` satisfies all conditions. -/
def Feas (N : Finset J) (a b : J → ℝ) (x : ℝ) : Prop := ∀ i ∈ N, 0 ≤ a i * x + b i

open Classical in
/-- The conditions that hold with equality at an endpoint. -/
noncomputable def ends (N : Finset J) (a b : J → ℝ) : Finset J :=
  N.filter fun j => ∃ x, a j * x + b j = 0 ∧ Feas N a b x

/-- No two conditions vanish together, and no constant condition vanishes. -/
structure Simple (N : Finset J) (a b : J → ℝ) : Prop where
  two : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → ∀ x, a i * x + b i = 0 → a j * x + b j = 0 → False
  const : ∀ i ∈ N, a i = 0 → b i ≠ 0

open Classical in
theorem card_pos_ends {N : Finset J} {a b : J → ℝ} (hs : Simple N a b) {x : ℝ}
    (hx : Feas N a b x) (hp : ∃ j ∈ N, 0 < a j) :
    ((ends N a b).filter fun j => 0 < a j).card = 1 := by
  obtain ⟨j, hj, hmax⟩ := (N.filter fun j => 0 < a j).exists_max_image (fun j => -b j / a j)
    (by obtain ⟨j, h1, h2⟩ := hp; exact ⟨j, mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hjN, hja⟩ := mem_filter.1 hj
  have root : ∀ i, 0 < a i → a i * (-b i / a i) + b i = 0 := fun i hi => by
    field_simp; ring
  have hle : -b j / a j ≤ x := by
    rw [div_le_iff₀ hja]; linarith [hx j hjN]
  have hfe : Feas N a b (-b j / a j) := by
    intro i hi
    rcases le_or_gt (a i) 0 with h | h
    · nlinarith [hx i hi, mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hle)]
    · have := hmax i (mem_filter.2 ⟨hi, h⟩)
      nlinarith [root i h, mul_nonneg h.le (sub_nonneg.2 this)]
  rw [card_eq_one]
  refine ⟨j, eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · exact mem_filter.2 ⟨mem_filter.2 ⟨hjN, _, root j hja, hfe⟩, hja⟩
  · intro i hi
    obtain ⟨hi, hia⟩ := mem_filter.1 hi
    obtain ⟨hiN, y, hy, hyf⟩ := mem_filter.1 hi
    by_contra hij
    have h1 := hyf j hjN
    have h2 := hfe i hiN
    have h3 : y ≤ -b j / a j := by
      by_contra hlt
      nlinarith [mul_pos hia (sub_pos.2 (not_le.1 hlt))]
    have h4 : -b j / a j ≤ y := by
      rw [div_le_iff₀ hja]; linarith
    have h5 : y = -b j / a j := le_antisymm h3 h4
    exact hs.two i hiN j hjN hij y hy (h5 ▸ root j hja)

omit [DecidableEq J] in
theorem ends_neg (N : Finset J) (a b : J → ℝ) : ends N (fun j => -a j) b = ends N a b := by
  classical
  ext j
  unfold ends Feas
  rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩ <;>
  · rintro ⟨x, h1, h2⟩
    exact ⟨-x, by linarith, fun i hi => by have := h2 i hi; linarith⟩

omit [DecidableEq J] in
theorem Simple.neg {N : Finset J} {a b : J → ℝ} (hs : Simple N a b) :
    Simple N (fun j => -a j) b where
  two i hi j hj hij x h1 h2 := hs.two i hi j hj hij (-x) (by linarith) (by linarith)
  const i hi h := hs.const i hi (by linarith)

open Classical in
/-- **Endpoint count.** -/
theorem card_ends {N : Finset J} {a b : J → ℝ} (hs : Simple N a b) :
    (ends N a b).card = if ∃ x, Feas N a b x then
      (if ∃ j ∈ N, 0 < a j then 1 else 0) + (if ∃ j ∈ N, a j < 0 then 1 else 0) else 0 := by
  split_ifs with hf hp hn hn
  all_goals first
    | obtain ⟨x, hx⟩ := hf
      have hsplit : (ends N a b).card = ((ends N a b).filter fun j => 0 < a j).card +
          ((ends N a b).filter fun j => a j < 0).card := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext j
          simp only [mem_union, mem_filter]
          refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
          obtain ⟨hjN, y, hy, -⟩ := mem_filter.1 h
          rcases lt_trichotomy (a j) 0 with h0 | h0 | h0
          · exact Or.inr ⟨h, h0⟩
          · exact absurd (by simpa [h0] using hy) (hs.const j hjN h0)
          · exact Or.inl ⟨h, h0⟩
        · exact disjoint_filter.2 fun j _ h1 h2 => lt_asymm h1 h2
      have hneg : (∃ j ∈ N, a j < 0) → ((ends N a b).filter fun j => a j < 0).card = 1 := by
        rintro ⟨j, hj, hja⟩
        have := card_pos_ends hs.neg (x := -x) (fun i hi => by have := hx i hi; linarith)
          ⟨j, hj, neg_pos.2 hja⟩
        rw [ends_neg] at this
        simpa using this
      have hzero : ∀ (p : J → Prop) [DecidablePred p], (¬ ∃ j ∈ N, p j) →
          ((ends N a b).filter p).card = 0 := by
        intro p _ h
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun j hj hpj => h ⟨j, (mem_filter.1 hj).1, hpj⟩
      rw [hsplit]
      first
        | rw [card_pos_ends hs hx hp]
        | rw [hzero _ hp]
      first
        | rw [hneg hn]
        | rw [hzero _ hn]
    | skip
  rw [card_eq_zero, ends, filter_eq_empty_iff]
  rintro j _ ⟨x, _, h⟩
  exact hf ⟨x, h⟩

end NineSites.Sep
