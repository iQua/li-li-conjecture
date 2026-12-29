import PlanarGap.Mix

/-!
# The best routing rate is attained

There are finitely many simple paths, so a routing is a point of a compact set.
-/

open Finset

namespace PlanarGap

variable {V E J : Type} {N : Net V E} {S : Sess V J}

/-- A session together with one of its simple paths. -/
abbrev Paths (N : Net V E) (S : Sess V J) :=
  {k : J × List (E × V) // N.IsPath (S.src k.1) k.2 (S.dst k.1)}

instance [Finite V] [Finite E] [Finite J] : Finite (Paths N S) := by
  classical
  cases nonempty_fintype V
  have h : {p : List (E × V) | p.length ≤ Fintype.card V}.Finite := List.finite_length_le _ _
  have : (Set.univ ×ˢ {p : List (E × V) | p.length ≤ Fintype.card V} : Set (J × _)).Finite :=
    Set.finite_univ.prod h
  have sub : {k : J × List (E × V) | N.IsPath (S.src k.1) k.2 (S.dst k.1)} ⊆
      Set.univ ×ˢ {p : List (E × V) | p.length ≤ Fintype.card V} := ?_
  · exact (this.subset sub).to_subtype
  rintro ⟨j, p⟩ hp
  refine ⟨trivial, ?_⟩
  have := hp.2.length_le_card
  simp only [verts, List.length_cons, List.length_map] at this
  show p.length ≤ _
  omega

theorem exists_edge {a b : V} (hab : a ≠ b) [DecidableEq E] {p : List (E × V)}
    (h : N.IsWalk a p b) : ∃ e, 1 ≤ load p e := by
  cases p with
  | nil => exact absurd h hab
  | cons x p => exact ⟨x.1, by simp [load]⟩

section
variable [DecidableEq E] [DecidableEq J]

/-- Every routing gives a weight to each simple path. -/
theorem weights [Fintype (Paths N S)] : ∀ R : List (Part V E J), Valid N S R →
    ∃ x : Paths N S → ℝ, (∀ k, 0 ≤ x k) ∧
      (∀ e, used R e = ∑ k, (load k.1.2 e : ℝ) * x k) ∧
      (∀ j, served R j = ∑ k, if k.1.1 = j then x k else 0)
  | [], _ => ⟨0, fun _ => le_refl _, by simp [used], by simp [served]⟩
  | y :: R, h => by
    classical
    obtain ⟨x, h1, h2, h3⟩ := weights R fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y List.mem_cons_self
    let k0 : Paths N S := ⟨(y.sess, y.path), hy.2⟩
    refine ⟨fun k => (if k = k0 then y.amount else 0) + x k, ?_, ?_, ?_⟩
    · intro k
      have := h1 k
      have := hy.1
      dsimp only
      split_ifs <;> linarith
    · intro e
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        mem_univ, ite_true]
      rw [← h2 e]
      simp [used, k0]
    · intro j
      have : ∀ k : Paths N S, (if k.1.1 = j then (if k = k0 then y.amount else 0) + x k else 0) =
          (if k = k0 then (if y.sess = j then y.amount else 0) else 0) +
            (if k.1.1 = j then x k else 0) := by
        intro k
        by_cases hk : k = k0
        · subst hk
          by_cases hj : y.sess = j <;> simp [k0, hj]
        · by_cases hj : k.1.1 = j <;> simp [hk, hj]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [← h3 j]
      simp [served]

/-- Conversely, weights on the simple paths form a routing. -/
theorem of_weights [Fintype (Paths N S)] (x : Paths N S → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ R : List (Part V E J), Valid N S R ∧ (∀ e, used R e = ∑ k, (load k.1.2 e : ℝ) * x k) ∧
      (∀ j, served R j = ∑ k, if k.1.1 = j then x k else 0) := by
  refine ⟨univ.toList.map fun k : Paths N S => ⟨k.1.1, k.1.2, x k⟩, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨hx k, k.2⟩
  · intro e
    rw [used, List.map_map]
    exact Finset.sum_map_toList _ _
  · intro j
    rw [served, List.map_map]
    exact Finset.sum_map_toList _ _

/-- The best routing rate exists. -/
theorem exists_flow [Finite V] [Finite E] [Finite J] [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j)
    {C : E → ℝ} (hC : ∀ e, 0 ≤ C e) {w : J → ℝ} (hw : ∀ j, 0 < w j) :
    ∃ r, IsGreatest {r | RouteRate N S C w r} r := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype J
  cases nonempty_fintype (Paths N S)
  let X : Set (Paths N S → ℝ) :=
    {x | (∀ k, 0 ≤ x k) ∧ ∀ e, ∑ k, (load k.1.2 e : ℝ) * x k ≤ C e}
  have Xclosed : IsClosed X := by
    have : X = {x | ∀ k, 0 ≤ x k} ∩ {x | ∀ e, ∑ k : Paths N S, (load k.1.2 e : ℝ) * x k ≤ C e} := rfl
    rw [this]
    refine IsClosed.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le (by fun_prop) continuous_const
  have Xbdd : X ⊆ Set.Icc 0 (fun _ => ∑ e, C e) := by
    intro x hx
    refine ⟨fun k => hx.1 k, fun k => ?_⟩
    obtain ⟨e, he⟩ := exists_edge (hne k.1.1) k.2.1
    have he' : (1 : ℝ) ≤ load k.1.2 e := by exact_mod_cast he
    calc x k ≤ (load k.1.2 e : ℝ) * x k := le_mul_of_one_le_left (hx.1 k) he'
      _ ≤ ∑ k : Paths N S, (load k.1.2 e : ℝ) * x k :=
          Finset.single_le_sum (f := fun k : Paths N S => (load k.1.2 e : ℝ) * x k)
            (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 k)) (mem_univ k)
      _ ≤ C e := hx.2 e
      _ ≤ ∑ e, C e := Finset.single_le_sum (fun e _ => hC e) (mem_univ e)
  have Xcompact : IsCompact X := isCompact_Icc.of_isClosed_subset Xclosed Xbdd
  have Xne : X.Nonempty := ⟨0, fun _ => le_refl _, fun e => by simpa using hC e⟩
  let g : (Paths N S → ℝ) → ℝ := fun x =>
    univ.inf' univ_nonempty fun j => (∑ k : Paths N S, if k.1.1 = j then x k else 0) / w j
  have gcont : Continuous g := by
    refine Continuous.finset_inf'_apply _ fun j _ => ?_
    refine Continuous.div_const (continuous_finsetSum _ fun k _ => ?_) _
    split_ifs
    · exact continuous_apply k
    · exact continuous_const
  obtain ⟨x, hx, hmax⟩ := Xcompact.exists_isMaxOn Xne gcont.continuousOn
  refine ⟨g x, ?_, ?_⟩
  · obtain ⟨R, h1, h2, h3⟩ := of_weights x hx.1
    refine ⟨R, h1, fun j => ?_, fun e => by rw [h2]; exact hx.2 e⟩
    rw [h3, ← le_div_iff₀ (hw j)]
    exact Finset.inf'_le (fun j => (∑ k : Paths N S, if k.1.1 = j then x k else 0) / w j) (mem_univ j)
  · rintro r ⟨R, h1, h2, h3⟩
    obtain ⟨y, hy1, hy2, hy3⟩ := weights R h1
    have hyX : y ∈ X := ⟨hy1, fun e => by rw [← hy2]; exact h3 e⟩
    refine le_trans ?_ (hmax hyX)
    refine Finset.le_inf' _ _ fun j _ => ?_
    rw [le_div_iff₀ (hw j), ← hy3]
    exact h2 j

/-- Connected sessions get a positive rate. -/
theorem exists_pos_rate [Finite V] [Finite E] [Finite J]
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j)) {C : E → ℝ} (hC : ∀ e, 0 < C e)
    {w : J → ℝ} (hw : ∀ j, 0 < w j) : ∃ r, 0 < r ∧ RouteRate N S C w r := by
  classical
  cases nonempty_fintype J
  choose p hp using hcon
  -- give every session the amount `δ w j`
  have ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ e,
      δ * ∑ j, (load (p j) e : ℝ) * w j < C e := by
    rw [Filter.eventually_all]
    intro e
    have hc : Continuous fun δ : ℝ => δ * ∑ j, (load (p j) e : ℝ) * w j := by fun_prop
    exact nhdsWithin_le_nhds
      (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hC e))
  obtain ⟨δ, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h2
  refine ⟨δ, hδ, univ.toList.map fun j => ⟨j, p j, δ * w j⟩, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨(mul_pos hδ (hw j)).le, hp j⟩
  · intro j
    rw [served, List.map_map]
    have : ((fun x : Part V E J => if x.sess = j then x.amount else 0) ∘
        fun j => (⟨j, p j, δ * w j⟩ : Part V E J)) = fun j' => if j' = j then δ * w j' else 0 := rfl
    rw [this, Finset.sum_map_toList]
    simp
  · intro e
    rw [used, List.map_map]
    have : ((fun x : Part V E J => (load x.path e : ℝ) * x.amount) ∘
        fun j => (⟨j, p j, δ * w j⟩ : Part V E J)) = fun j => (load (p j) e : ℝ) * (δ * w j) := rfl
    rw [this, Finset.sum_map_toList]
    refine le_trans (le_of_eq ?_) (h1 e).le
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end

end PlanarGap
