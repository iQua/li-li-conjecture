import NineSites.Homology

set_option autoImplicit false

/-!
# The rank rule

When the generators are flats of the rows, those of rank at most `k` do not
matter for homology in degree `k`. The proof is an induction on the rank with the gluing step.
-/
namespace NineSites.Sep
open Finset Module

variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (R : J → V)

/-- `Z` contains every row spanned by its rows. -/
def Flat (Z : Finset J) : Prop := ∀ j, R j ∈ sp R Z → j ∈ Z

noncomputable def rk (Z : Finset J) : ℕ := finrank ℝ (sp R Z)

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℝ V] in
theorem sp_mono {Y Z : Finset J} (h : Y ⊆ Z) : sp R Y ≤ sp R Z :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

variable {R}

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem Flat.inter {Y Z : Finset J} (hY : Flat R Y) (hZ : Flat R Z) : Flat R (Y ∩ Z) :=
  fun j hj => mem_inter.2 ⟨hY j (sp_mono R inter_subset_left hj),
    hZ j (sp_mono R inter_subset_right hj)⟩

omit [Fintype J] [DecidableEq J] in
theorem Flat.rk_lt {Y Z : Finset J} (hY : Flat R Y) (h : Y ⊆ Z) (hne : Y ≠ Z) :
    rk R Y < rk R Z := by
  refine lt_of_le_of_ne (Submodule.finrank_mono (sp_mono R h)) fun he => hne ?_
  have h1 := Submodule.eq_of_le_of_finrank_eq (sp_mono R h) he
  exact Subset.antisymm h fun j hj => hY j (h1 ▸ Submodule.subset_span ⟨j, hj, rfl⟩)

omit [Fintype J] [DecidableEq J] in
theorem eq_empty_of_rk (hR : ∀ j, R j ≠ 0) {Z : Finset J} (h : rk R Z = 0) : Z = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro j hj
  have h1 : R j ∈ sp R Z := Submodule.subset_span ⟨j, hj, rfl⟩
  rw [rk, Submodule.finrank_eq_zero] at h
  rw [h, Submodule.mem_bot] at h1
  exact hR j h1

theorem gen_cons (Z : Finset J) (L : List (Finset J)) :
    {Y | Y ∈ Z :: L} = insert Z {Y | Y ∈ L} := by ext Y; simp

/-- Adding one flat of low rank, given the statement one degree lower. -/
theorem rank_step (hR : ∀ j, R j ≠ 0) (k : ℕ)
    (low : ∀ L : List (Finset J), (∀ Z ∈ L, Flat R Z ∧ rk R Z + 1 ≤ k) →
      Vanishes (Gen {Z | Z ∈ L}) k ∨ k = 0)
    {Z : Finset J} (hZ : Flat R Z) (hr : rk R Z ≤ k) {L : List (Finset J)}
    (hL : ∀ Y ∈ L, Flat R Y) (h : Vanishes (Gen {Y | Y ∈ L}) (k + 1)) :
    Vanishes (Gen {Y | Y ∈ Z :: L}) (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hZe := eq_empty_of_rk hR (Nat.le_zero.1 hr)
    refine h.congr ?_ fun τ ⟨Y, hY, hs⟩ _ => ⟨Y, List.mem_cons_of_mem _ hY, hs⟩
    rintro τ ⟨Y, hY, hs⟩ hc
    rcases List.mem_cons.1 hY with rfl | hY
    · rw [hZe, subset_empty] at hs
      rw [hs, card_empty] at hc
      exact absurd hc (by simp)
    · exact ⟨Y, hY, hs⟩
  rw [gen_cons]
  refine vanishes_split h ?_
  by_cases hin : ∃ Y ∈ L, Z ⊆ Y
  · obtain ⟨Y, hY, hs⟩ := hin
    refine (vanishes_simplex Z k (Or.inr hk)).congr ?_ fun τ hτ _ =>
      ⟨Z ∩ Y, ⟨Y, hY, rfl⟩, subset_inter hτ (hτ.trans hs)⟩
    rintro τ ⟨_, ⟨W, _, rfl⟩, hs⟩ _
    exact hs.trans inter_subset_left
  · rw [gen_image_inter]
    refine (low _ fun W hW => ?_).resolve_right hk.ne'
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hW
    refine ⟨hZ.inter (hL Y hY), ?_⟩
    have := (hZ.inter (hL Y hY)).rk_lt inter_subset_left fun he =>
      hin ⟨Y, hY, by rw [← he]; exact inter_subset_right⟩
    omega

theorem rank_low (hR : ∀ j, R j ≠ 0) : ∀ (k : ℕ) (L : List (Finset J)),
    (∀ Z ∈ L, Flat R Z ∧ rk R Z + 1 ≤ k) → Vanishes (Gen {Z | Z ∈ L}) k ∨ k = 0 := by
  intro k
  induction k with
  | zero => exact fun _ _ => Or.inr rfl
  | succ k ih =>
    intro L hL
    left
    induction L with
    | nil => exact vanishes_of_none fun τ ⟨Z, hZ, _⟩ => absurd hZ (by simp)
    | cons Z L ihL =>
      have h1 := hL Z (List.mem_cons_self ..)
      exact rank_step hR k ih h1.1 (Nat.le_of_succ_le_succ h1.2)
        (fun Y hY => (hL Y (List.mem_cons_of_mem _ hY)).1)
        (ihL fun Y hY => hL Y (List.mem_cons_of_mem _ hY))

/-- **The rank rule.** Generating flats of rank at most `k` may be discarded in degree `k`. -/
theorem vanishes_of_rank (hR : ∀ j, R j ≠ 0) (k : ℕ) (F : List (Finset J))
    (hF : ∀ Z ∈ F, Flat R Z) (h : Vanishes (Gen {Z | Z ∈ F}) (k + 1)) :
    ∀ G : List (Finset J), (∀ Z ∈ G, Flat R Z ∧ rk R Z ≤ k) →
      Vanishes (Gen {Z | Z ∈ G ++ F}) (k + 1) := by
  intro G
  induction G with
  | nil => exact fun _ => h
  | cons Z G ih =>
    intro hG
    have h1 := hG Z (List.mem_cons_self ..)
    refine rank_step hR k (rank_low hR k) h1.1 h1.2 (fun Y hY => ?_)
      (ih fun Y hY => hG Y (List.mem_cons_of_mem _ hY))
    rcases List.mem_append.1 hY with hY | hY
    · exact (hG Y (List.mem_cons_of_mem _ hY)).1
    · exact hF Y hY

end NineSites.Sep
