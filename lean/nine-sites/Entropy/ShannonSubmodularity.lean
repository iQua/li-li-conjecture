import Entropy.StrongSubadditivity

set_option autoImplicit false

/-! # Connecting finite Shannon entropy to the proved polymatroid kernel -/
namespace NonlinearStar
open Finset
namespace FiniteLaw
variable {Ω α β Γ C A B : Type*} [Fintype Ω] [DecidableEq Ω]
  [DecidableEq α] [DecidableEq β] (p : FiniteLaw Ω) (X : α → Ω → β)

theorem agree_symm {S : Finset α} {ω ν : Ω} (h : Agree X S ω ν) : Agree X S ν ω :=
  fun a ha => (h a ha).symm

theorem agree_trans {S : Finset α} {ω ν ξ : Ω}
    (h : Agree X S ω ν) (h' : Agree X S ν ξ) : Agree X S ω ξ :=
  fun a ha => (h a ha).trans (h' a ha)

theorem agree_subset {S T : Finset α} (h : S ⊆ T) {ω ν : Ω}
    (ht : Agree X T ω ν) : Agree X S ω ν := fun a ha => ht a (h ha)

theorem agree_union (S T : Finset α) (ω ν : Ω) :
    Agree X (S ∪ T) ω ν ↔ Agree X S ω ν ∧ Agree X T ω ν := by
  constructor
  · intro h
    exact ⟨agree_subset X subset_union_left h, agree_subset X subset_union_right h⟩
  · rintro ⟨hs, ht⟩ a ha
    rcases mem_union.mp ha with ha | ha
    · exact hs a ha
    · exact ht a ha

/-- The finite observation-cell code records exactly the joint observation. -/
theorem cell_eq_iff (S : Finset α) (ω ν : Ω) :
    cell X S ω = cell X S ν ↔ Agree X S ω ν := by
  constructor
  · intro heq
    have hmem := (mem_cell X S ω ω).mpr (agree_refl X S ω)
    rw [heq] at hmem
    exact (mem_cell X S ν ω).mp hmem
  · intro h
    ext ξ
    simp only [mem_cell]
    exact ⟨fun hξ => agree_trans X hξ h,
      fun hξ => agree_trans X hξ (agree_symm X h)⟩

theorem pushMass_eq_cellMass [Fintype Γ] [DecidableEq Γ]
    (f : Ω → Γ) (S : Finset α) (ω : Ω)
    (heq : ∀ ν, f ν = f ω ↔ Agree X S ν ω) :
    p.pushMass f (f ω) = p.cellMass X S ω := by
  classical
  unfold pushMass cellMass cell
  rw [sum_filter]
  apply sum_congr rfl
  intro ν _
  simp only [heq ν]

section Marginals
variable [Fintype C] [Fintype A] [Fintype B]
  [DecidableEq C] [DecidableEq A] [DecidableEq B]
  (f : Ω → C) (g : Ω → A) (h : Ω → B)

/-- First two coordinates of an actual triple pushforward. -/
theorem triple_left (c : C) (a : A) :
    (∑ b, p.pushMass (fun ω => (f ω, g ω, h ω)) (c, a, b)) =
      p.pushMass (fun ω => (f ω, g ω)) (c, a) := by
  unfold pushMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hf : f ω = c <;> by_cases hg : g ω = a <;> simp [hf, hg]

theorem triple_right (c : C) (b : B) :
    (∑ a, p.pushMass (fun ω => (f ω, g ω, h ω)) (c, a, b)) =
      p.pushMass (fun ω => (f ω, h ω)) (c, b) := by
  unfold pushMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hf : f ω = c <;> by_cases hh : h ω = b <;> simp [hf, hh]

theorem pair_left (c : C) :
    (∑ a, p.pushMass (fun ω => (f ω, g ω)) (c, a)) = p.pushMass f c := by
  unfold pushMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hf : f ω = c <;> simp [hf]

theorem triple_total (c : C) :
    (∑ a, ∑ b, p.pushMass (fun ω => (f ω, g ω, h ω)) (c, a, b)) = p.pushMass f c := by
  simp_rw [p.triple_left f g h]
  exact p.pair_left f g c

end Marginals

/-- Finite Shannon submodularity, with arbitrary finite laws including zero weights. -/
theorem shannon_submod (S T : Finset α) :
    p.shannon X (S ∪ T) + p.shannon X (S ∩ T) ≤ p.shannon X S + p.shannon X T := by
  classical
  let f : Ω → Finset Ω := cell X (S ∩ T)
  let g : Ω → Finset Ω := cell X S
  let h : Ω → Finset Ω := cell X T
  let obs : Ω → Finset Ω × Finset Ω × Finset Ω := fun ω => (f ω, g ω, h ω)
  let q : Finset Ω → Finset Ω → Finset Ω → ℝ := fun c a b => p.pushMass obs (c, a, b)
  have hnon : ∀ c a b, 0 ≤ q c a b := fun c a b => p.pushMass_nonneg obs _
  have hq (ω : Ω) : q (f ω) (g ω) (h ω) = p.cellMass X (S ∪ T) ω := by
    apply p.pushMass_eq_cellMass X obs (S ∪ T) ω
    intro ν
    simp only [obs, f, g, h, Prod.mk.injEq, cell_eq_iff, agree_union]
    constructor
    · rintro ⟨_, hs, ht⟩; exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨agree_subset X inter_subset_left hs, hs, ht⟩
  have hl (ω : Ω) : FiniteTriple.left q (f ω) (g ω) = p.cellMass X S ω := by
    change (∑ b, p.pushMass (fun ω => (f ω, g ω, h ω)) (f ω, g ω, b)) = _
    rw [p.triple_left f g h]
    apply p.pushMass_eq_cellMass X (fun ω => (f ω, g ω)) S ω
    intro ν
    simp only [f, g, Prod.mk.injEq, cell_eq_iff]
    exact ⟨fun hh => hh.2, fun hs => ⟨agree_subset X inter_subset_left hs, hs⟩⟩
  have hr (ω : Ω) : FiniteTriple.right q (f ω) (h ω) = p.cellMass X T ω := by
    change (∑ a, p.pushMass (fun ω => (f ω, g ω, h ω)) (f ω, a, h ω)) = _
    rw [p.triple_right f g h]
    apply p.pushMass_eq_cellMass X (fun ω => (f ω, h ω)) T ω
    intro ν
    simp only [f, h, Prod.mk.injEq, cell_eq_iff]
    exact ⟨fun hh => hh.2, fun ht => ⟨agree_subset X inter_subset_right ht, ht⟩⟩
  have ht (ω : Ω) : FiniteTriple.total q (f ω) = p.cellMass X (S ∩ T) ω := by
    change (∑ a, ∑ b, p.pushMass (fun ω => (f ω, g ω, h ω)) (f ω, a, b)) = _
    rw [p.triple_total f g h]
    apply p.pushMass_eq_cellMass X f (S ∩ T) ω
    intro ν
    exact cell_eq_iff X _ _ _
  have hg := FiniteTriple.conditional_information_nonneg q hnon
  have hp := p.pushforward_sum obs (fun z =>
    Real.log (q z.1 z.2.1 z.2.2) + Real.log (FiniteTriple.total q z.1) -
      Real.log (FiniteTriple.left q z.1 z.2.1) - Real.log (FiniteTriple.right q z.1 z.2.2))
  simp only [Fintype.sum_prod_type] at hp
  change (∑ c, ∑ a, ∑ b, q c a b * _) = _ at hp
  rw [hp] at hg
  simp only [obs, hq, hl, hr, ht] at hg
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hg
  unfold shannon
  linarith

/-- Actual finite Shannon entropy supplies every field of the polymatroid kernel. -/
noncomputable def entropy : Entropy α where
  H := p.shannon X
  empty := p.shannon_empty X
  mono := fun hh => p.shannon_mono X hh
  submod := p.shannon_submod X

theorem determined_of_functionOf {M A : Finset α} (h : FunctionOf X M A) :
    (p.entropy X).Determined M A := p.shannon_union_of_functionOf X h

end FiniteLaw
end NonlinearStar
