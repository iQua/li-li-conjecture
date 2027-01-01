import NineSites.Orbit
import NineSites.Remove
import NineSites.BudgetSound
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false

/-! # A list that is closed under the generators contains the whole orbit -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-- Adjacent exchanges and one change of sign generate all relabelings. -/
theorem all_relabelings {Q : (Fin 9 → Bool) → (Fin 9 → Fin 9) → Prop}
    (h0 : Q (fun _ => false) id)
    (hs : ∀ σ π, Q σ π → ∀ i : Fin 8, Q (σ ∘ Equiv.swap i.castSucc i.succ)
      (π ∘ Equiv.swap i.castSucc i.succ))
    (hn : ∀ σ π, Q σ π → Q (fun i => xor (decide (i = 0)) (σ i)) π) :
    ∀ σ π, Function.Bijective π → Q σ π := by
  have perm : ∀ ρ : Equiv.Perm (Fin 9), ∀ σ π, Q σ π → Q (σ ∘ ρ) (π ∘ ρ) := by
    intro ρ
    have hρ : ρ ∈ Submonoid.closure (Set.range fun i : Fin 8 => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hρ using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact fun σ π h => hs σ π h i
    | one => exact fun σ π h => h
    | mul x y _ _ hx hy => exact fun σ π h => hy _ _ (hx σ π h)
  have flip : ∀ (a : Fin 9) σ π, Q σ π → Q (fun i => xor (decide (i = a)) (σ i)) π := by
    intro a σ π h
    have h1 := perm (Equiv.swap 0 a) _ _ (hn _ _ (perm (Equiv.swap 0 a) σ π h))
    have e1 : (π ∘ Equiv.swap 0 a) ∘ Equiv.swap 0 a = π := by funext i; simp
    have e2 : (fun i => xor (decide (i = 0)) ((σ ∘ Equiv.swap 0 a) i)) ∘ Equiv.swap 0 a =
        fun i => xor (decide (i = a)) (σ i) := by
      funext i
      simp only [Function.comp, Equiv.swap_apply_self]
      congr 1
      rw [decide_eq_decide, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rwa [e1, e2] at h1
  have signs : ∀ (A : Finset (Fin 9)) σ π, Q σ π → Q (fun i => xor (decide (i ∈ A)) (σ i)) π := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro σ π h; simpa using h
    | insert a A ha ih =>
      intro σ π h
      have h1 := flip a _ _ (ih σ π h)
      have e : (fun i => xor (decide (i = a)) (xor (decide (i ∈ A)) (σ i))) =
          fun i => xor (decide (i ∈ insert a A)) (σ i) := by
        funext i
        by_cases h2 : i = a
        · subst h2; simp [ha]
        · simp [h2]
      rwa [e] at h1
  intro σ π hπ
  have h1 := signs (univ.filter fun i => σ i = true) _ _
    (perm (Equiv.ofBijective π hπ) _ _ h0)
  have e : (fun i => xor (decide (i ∈ univ.filter fun i => σ i = true))
      (((fun _ => false) ∘ (Equiv.ofBijective π hπ) : Fin 9 → Bool) i)) = σ := by
    funext i; simp
  rw [e] at h1; exact h1

theorem moves_ok : ∀ g ∈ moves, g.ok = true := by decide +kernel

def swapMove (i : ℕ) : Signed :=
  ⟨(Array.range 9).map fun j => if j = i then i + 1 else if j = i + 1 then i else j,
    Array.replicate 9 false⟩

def signMove : Signed := ⟨Array.range 9, (Array.replicate 9 false).set! 0 true⟩

theorem moves_eq : moves = signMove :: (List.range 8).map swapMove := rfl

theorem swapMove_at : ∀ (i : Fin 8) (j : Fin 9),
    (swapMove i).at j = (Equiv.swap i.castSucc i.succ j).val ∧ (swapMove i).sign j = false := by
  decide +kernel

theorem signMove_at : ∀ j : Fin 9, signMove.at j = j.val ∧ signMove.sign j = decide (j = 0) := by
  decide +kernel

/-! ### Sets built by insertion -/

theorem contains_fold {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] (f : β → α) (y : α) :
    ∀ (l : List β) (S : Std.HashSet α), (l.foldl (fun S x => S.insert (f x)) S).contains y = true ↔
      S.contains y = true ∨ ∃ x ∈ l, f x = y
  | [], S => by simp
  | b :: l, S => by
    rw [List.foldl_cons, contains_fold f y l, Std.HashSet.contains_insert, Bool.or_eq_true,
      beq_iff_eq]
    constructor
    · rintro ((h | h) | ⟨x, hx, h⟩)
      · exact Or.inr ⟨b, List.mem_cons_self, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact Or.inl (Or.inr h)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨x, hx, h⟩

theorem isOrbit_spec {z : Array Int} {L : Array (Array Int)} (h : isOrbit z L = true) (σ : Fin 9 → Bool)
    {π : Fin 9 → Fin 9} (hπ : Function.Bijective π) :
    ∃ a ∈ L, a.getD 0 0 = z.getD 0 0 ∧ matOf 9 a = pull σ π (matOf 9 z) := by
  unfold isOrbit at h
  dsimp only at h
  have hS : ∀ y, (L.foldl (fun S x => S.insert x) (∅ : Std.HashSet (Array Int))).contains y = true ↔
      y ∈ L := by
    intro y
    rw [← Array.foldl_toList, contains_fold (fun x => x) y L.toList ∅]
    simp
  rw [Bool.and_eq_true, Bool.and_eq_true, hS, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨hz, h⟩, -⟩ := h
  have step : ∀ a ∈ L, ∀ g ∈ moves, pulled a g ∈ L := fun a ha g hg =>
    (hS _).1 (List.all_eq_true.1 (h a ha) g hg)
  refine all_relabelings (Q := fun σ π => ∃ a ∈ L, a.getD 0 0 = z.getD 0 0 ∧
    matOf 9 a = pull σ π (matOf 9 z)) ?_ ?_ ?_ σ π hπ
  · refine ⟨z, hz, rfl, ?_⟩
    funext i j; simp [pull, sg]
  · rintro σ π ⟨a, ha, h1, h2⟩ i
    have hg : swapMove i ∈ moves := by
      rw [moves_eq]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 i.isLt))
    have hok := moves_ok _ hg
    refine ⟨_, step a ha _ hg, by rw [pulled_zero, h1], ?_⟩
    rw [pulled_mat a hok, h2, pull_pull]
    have e1 : (swapMove i).map hok = Equiv.swap i.castSucc i.succ := by
      funext j; exact Fin.ext (swapMove_at i j).1
    have e2 : (swapMove i).sgn = fun _ => false := by funext j; exact (swapMove_at i j).2
    rw [e1, e2]
    congr 1
    funext j; simp
  · rintro σ π ⟨a, ha, h1, h2⟩
    have hg : signMove ∈ moves := by rw [moves_eq]; exact List.mem_cons_self
    have hok := moves_ok _ hg
    refine ⟨_, step a ha _ hg, by rw [pulled_zero, h1], ?_⟩
    rw [pulled_mat a hok, h2, pull_pull]
    have e1 : signMove.map hok = id := by funext j; exact Fin.ext (signMove_at j).1
    have e2 : signMove.sgn = fun j => decide (j = 0) := by funext j; exact (signMove_at j).2
    rw [e1, e2]; rfl

theorem orbit_list {z : Array Int} {L : Array (Array Int)} (h : isOrbit z L = true)
    {Z : Finset (RowT 9)} (hZ : Z ∈ Orbit z) : ∃ a ∈ L, zset univ (vecOf 9 a) = Z := by
  obtain ⟨σ, π, hπ, rfl⟩ := hZ
  obtain ⟨a, ha, h1, h2⟩ := isOrbit_spec h σ hπ
  exact ⟨a, ha, by unfold vecOf; rw [h1, h2]⟩

theorem pull_back {π : Fin 9 → Fin 9} (hπ : Function.Bijective π) (σ : Fin 9 → Bool) :
    ∃ (τ : Fin 9 → Bool) (ρ : Fin 9 → Fin 9), Function.Bijective ρ ∧
      ∀ r : Fin 9 → Fin 9 → ℝ, pull τ ρ (pull σ π r) = r := by
  let e := Equiv.ofBijective π hπ
  have e1 : ∀ i, π (e.symm i) = i := fun i => e.apply_symm_apply i
  refine ⟨fun i => σ (e.symm i), e.symm, e.symm.bijective, fun r => ?_⟩
  rw [pull_pull]
  funext i j
  simp only [pull, Function.comp, e1, Bool.xor_self]
  simp [sg]

/-- `a` is a relabeling of `z`. -/
def Rel (z a : Array Int) : Prop := a.getD 0 0 = z.getD 0 0 ∧
  ∃ (σ : Fin 9 → Bool) (π : Fin 9 → Fin 9), Function.Bijective π ∧ matOf 9 a = pull σ π (matOf 9 z)

theorem Rel.refl (z : Array Int) : Rel z z :=
  ⟨rfl, fun _ => false, id, Function.bijective_id, by funext i j; simp [pull, sg]⟩

theorem Rel.mem {z a : Array Int} (h : Rel z a) : zset univ (vecOf 9 a) ∈ Orbit z := by
  obtain ⟨h1, σ, π, hπ, h2⟩ := h
  exact ⟨σ, π, hπ, by unfold vecOf; rw [h1, h2]⟩

theorem reached_spec {z : Array Int} : ∀ (l : List (Array Int)) (S : Std.HashSet (Array Int)),
    (∀ y, S.contains y = true → Rel z y) → reached S l = true → ∀ x ∈ l, Rel z x
  | [], _, _, _, x, hx => absurd hx (by simp)
  | a :: l, S, hS, h, x, hx => by
    unfold reached at h
    rw [Bool.and_eq_true] at h
    obtain ⟨g, hg, h1⟩ := List.any_eq_true.1 h.1
    have hok := moves_ok g hg
    have ha : Rel z a := by
      obtain ⟨h2, σ, π, hπ, h3⟩ := hS _ h1
      obtain ⟨τ, ρ, hρ, h4⟩ := pull_back (Signed.bij hok) g.sgn
      refine ⟨by rw [← h2, pulled_zero], fun i => xor (τ i) (σ (ρ i)), π ∘ ρ, hπ.comp hρ, ?_⟩
      rw [← h4 (matOf 9 a), ← pulled_mat a hok, h3, pull_pull]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · refine reached_spec l (S.insert a) (fun y hy => ?_) h.2 x hx
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
      rcases hy with rfl | hy
      exacts [ha, hS y hy]

theorem isOrbit_rel {z : Array Int} {L : Array (Array Int)} (h : isOrbit z L = true) :
    ∀ a ∈ L, Rel z a := by
  unfold isOrbit at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  intro a ha
  rw [← Array.mem_toList_iff] at ha
  split at h
  · exact absurd h (by simp)
  · rename_i x l e
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [e] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Rel.refl _
    · refine reached_spec l _ (fun y hy => ?_) h a ha
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
      rcases hy with rfl | hy
      · exact Rel.refl _
      · simp at hy

end NineSites.Topo
