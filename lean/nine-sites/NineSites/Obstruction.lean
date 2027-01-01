import NineSites.Moment
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false

/-! # The local obstruction: counting and conclusion -/
namespace NineSites.Mom
open Finset Module

variable {V : Type} [DecidableEq V] [Fintype V] {t : ℝ} {r : V → V → ℝ}

/-- A triple with a vanishing row. -/
def Tt (t : ℝ) (r : V → V → ℝ) (i j k : V) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ a b c, rho t r i j k a b c = 0

omit [DecidableEq V] [Fintype V] in
theorem Tt.swap12 (hs : ∀ i j, r i j = r j i) {i j k : V} (h : Tt t r i j k) : Tt t r j i k := by
  obtain ⟨h1, h2, h3, a, b, c, h⟩ := h
  exact ⟨h1.symm, h3, h2, b, a, c, by rw [rho_swap12 hs]; exact h⟩

omit [DecidableEq V] [Fintype V] in
theorem Tt.swap23 (hs : ∀ i j, r i j = r j i) {i j k : V} (h : Tt t r i j k) : Tt t r i k j := by
  obtain ⟨h1, h2, h3, a, b, c, h⟩ := h
  exact ⟨h2, h1, h3.symm, a, c, b, by rw [rho_swap23 hs]; exact h⟩

/-- Symmetric matrices with constant diagonal, by coordinates. -/
def mat (x : Option (powersetCard 2 (univ : Finset V)) → ℝ) (i j : V) : ℝ :=
  if h : i = j then x none else x (some ⟨{i, j}, by simp [mem_powersetCard, card_pair h]⟩)

theorem mat_self (x : Option (powersetCard 2 (univ : Finset V)) → ℝ) (i : V) :
    mat x i i = x none := by simp [mat]

theorem mat_symm (x : Option (powersetCard 2 (univ : Finset V)) → ℝ) (i j : V) :
    mat x i j = mat x j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [mat, h, Ne.symm h, dite_false, pair_comm i j]

/-- The hypothesis that the vanishing rows determine `r` up to scaling. -/
def Full (t : ℝ) (r : V → V → ℝ) : Prop :=
  ∀ (h : V → V → ℝ) (s : ℝ), (∀ i j, h i j = h j i) → (∀ i, h i i = s) →
    (∀ i j k a b c, rho t r i j k a b c = 0 → rho s h i j k a b c = 0) →
    ∃ c : ℝ, ∀ i j, h i j = c * r i j

omit [DecidableEq V] [Fintype V] in
/-- Rows with a repeated index. -/
theorem degenerate (hs : ∀ i j, r i j = r j i) (hd : ∀ i, r i i = t) (ht : 0 < t)
    (hlt : ∀ i j, i ≠ j → |r i j| < t) {h : V → V → ℝ} {s : ℝ} (hs' : ∀ i j, h i j = h j i)
    (hd' : ∀ i, h i i = s) {i j k : V} {a b c : Bool} (hdeg : i = j ∨ i = k ∨ j = k)
    (h0 : rho t r i j k a b c = 0) : rho s h i j k a b c = 0 := by
  have key : ∀ i k a b c, rho t r i i k a b c = 0 → rho s h i i k a b c = 0 := by
    intro i k a b c h0
    unfold rho at h0 ⊢
    rw [hd] at h0
    rw [hd']
    by_cases e : i = k
    · subst e
      rw [hd] at h0
      rw [hd']
      cases a <;> cases b <;> cases c <;> norm_num [sg] at h0 ⊢ <;> linarith
    · have := abs_lt.1 (hlt i k e)
      cases a <;> cases b <;> cases c <;> norm_num [sg] at h0 ⊢ <;> linarith
  rcases hdeg with rfl | rfl | rfl
  · exact key _ _ _ _ _ h0
  · rw [← rho_swap23 hs']; exact key _ _ _ _ _ (by rw [← h0]; exact rho_swap23 hs _ _ _ _ _ _)
  · rw [← rho_swap12 hs', ← rho_swap23 hs']
    exact key _ _ _ _ _ (((rho_swap23 hs _ _ _ _ _ _).trans (rho_swap12 hs _ _ _ _ _ _)).trans h0)

open Classical in
/-- The vanishing triples as sets. -/
noncomputable def TT (t : ℝ) (r : V → V → ℝ) : Finset (Finset V) :=
  univ.filter fun T => ∃ i j k, T = {i, j, k} ∧ Tt t r i j k

/-- At least as many vanishing triples as pairs. -/
theorem card_TT (hs : ∀ i j, r i j = r j i) (hd : ∀ i, r i i = t) (ht : 0 < t)
    (hlt : ∀ i j, i ≠ j → |r i j| < t) (hfull : Full t r) [Nonempty V] :
    (powersetCard 2 (univ : Finset V)).card ≤ (TT t r).card := by
  classical
  have hch : ∀ T : TT t r, ∃ q : V × V × V × Bool × Bool × Bool, T.val = {q.1, q.2.1, q.2.2.1} ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
      rho t r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 = 0 := by
    rintro ⟨T, hT⟩
    obtain ⟨i, j, k, e, h1, h2, h3, a, b, c, h⟩ := (mem_filter.1 hT).2
    exact ⟨(i, j, k, a, b, c), e, h1, h2, h3, h⟩
  choose q hq h1 h2 h3 h0 using hch
  let L : (Option (powersetCard 2 (univ : Finset V)) → ℝ) →ₗ[ℝ] (TT t r → ℝ) :=
    { toFun := fun x T => rho (x none) (mat x) (q T).1 (q T).2.1 (q T).2.2.1 (q T).2.2.2.1
        (q T).2.2.2.2.1 (q T).2.2.2.2.2
      map_add' := fun x y => by
        funext T
        simp only [rho, mat, h1 T, h2 T, h3 T, dite_false, Pi.add_apply]; ring
      map_smul' := fun c x => by
        funext T
        simp only [rho, mat, h1 T, h2 T, h3 T, dite_false, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let x0 : Option (powersetCard 2 (univ : Finset V)) → ℝ := fun o =>
    match o with
    | none => t
    | some e => if h : ∃ q : V × V, e.val = {q.1, q.2} ∧ q.1 ≠ q.2 then r h.choose.1 h.choose.2 else 0
  have hx0 : ∀ i j, mat x0 i j = r i j := by
    intro i j
    by_cases h : i = j
    · subst h; rw [mat_self, hd]
    · have he : ∃ q : V × V, ({i, j} : Finset V) = {q.1, q.2} ∧ q.1 ≠ q.2 := ⟨(i, j), rfl, h⟩
      simp only [mat, h, dite_false, x0, dite_eq_left he]
      obtain ⟨e, hne⟩ := he.choose_spec
      have h4 : he.choose.1 ∈ ({i, j} : Finset V) := (Finset.ext_iff.1 e _).2 (by simp)
      have h5 : he.choose.2 ∈ ({i, j} : Finset V) := (Finset.ext_iff.1 e _).2 (by simp)
      rw [mem_insert, mem_singleton] at h4 h5
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rw [h4, h5] at hne ⊢
      · exact absurd rfl hne
      · exact hs j i
      · exact absurd rfl hne
  have hker : LinearMap.ker L ≤ Submodule.span ℝ {x0} := by
    intro x hx
    obtain ⟨c, hc⟩ := hfull (mat x) (x none) (mat_symm x) (mat_self x) fun i j k a b c h => by
      by_cases hdeg : i = j ∨ i = k ∨ j = k
      · exact degenerate hs hd ht hlt (mat_symm x) (mat_self x) hdeg h
      · push Not at hdeg
        obtain ⟨hij, hik, hjk⟩ := hdeg
        have hT : ({i, j, k} : Finset V) ∈ TT t r :=
          mem_filter.2 ⟨mem_univ _, i, j, k, rfl, hij, hik, hjk, a, b, c, h⟩
        have h4 := congrFun (LinearMap.mem_ker.1 hx) ⟨_, hT⟩
        refine Eq.trans ?_ h4
        exact same_row hs hlt (h1 _) (h2 _) (h3 _) (hq ⟨_, hT⟩) hij hik hjk (h0 ⟨_, hT⟩) h _
          (mat_symm x)
    rw [Submodule.mem_span_singleton]
    refine ⟨c, funext fun o => ?_⟩
    rcases o with _ | ⟨e, he⟩
    · obtain ⟨i⟩ := ‹Nonempty V›
      have := hc i i
      rw [mat_self, hd] at this
      exact this.symm
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he).2
      have := hc i j
      rw [← hx0] at this
      simp only [mat, hij, dite_false] at this
      exact this.symm
  have h4 := LinearMap.finrank_range_add_finrank_ker L
  have h5 := Submodule.finrank_mono hker
  have h6 : finrank ℝ (Submodule.span ℝ {x0}) ≤ 1 := by
    have := finrank_span_finset_le_card (R := ℝ) ({x0} : Finset _)
    rwa [Set.finrank, coe_singleton, card_singleton] at this
  have h7 := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h7
  rw [finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_coe] at h4
  omega

open Classical in
noncomputable def nb (t : ℝ) (r : V → V → ℝ) (i j : V) : Finset V := univ.filter (Tt t r i j)

theorem card_above (hs : ∀ i j, r i j = r j i) {i j : V} (hij : i ≠ j) :
    ((TT t r).filter fun T => {i, j} ⊆ T).card = (nb t r i j).card := by
  classical
  symm
  refine card_bij (fun k _ => {i, j, k}) (fun k hk => ?_) (fun k hk l hl e => ?_) fun T hT => ?_
  · have := (mem_filter.1 hk).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, i, j, k, rfl, this⟩, ?_⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    tauto
  · have h1 := (mem_filter.1 hk).2
    have : k ∈ ({i, j, l} : Finset V) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h.symm h1.2.1
    · exact absurd h.symm h1.2.2.1
    · exact h
  · obtain ⟨hT, hsub⟩ := mem_filter.1 hT
    obtain ⟨a, b, c, rfl, h⟩ := (mem_filter.1 hT).2
    have hi : i ∈ ({a, b, c} : Finset V) := hsub (by simp)
    have hj : j ∈ ({a, b, c} : Finset V) := hsub (by simp)
    simp only [mem_insert, mem_singleton] at hi hj
    have mk : ∀ k, Tt t r i j k → ({i, j, k} : Finset V) = {a, b, c} →
        ∃ k, ∃ (_ : k ∈ nb t r i j), ({i, j, k} : Finset V) = {a, b, c} :=
      fun k h e => ⟨k, mem_filter.2 ⟨mem_univ _, h⟩, e⟩
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact mk c h rfl
    · exact mk b (h.swap23 hs) (by ext x; simp only [mem_insert, mem_singleton]; tauto)
    · exact mk c (h.swap12 hs) (by ext x; simp only [mem_insert, mem_singleton]; tauto)
    · exact absurd rfl hij
    · exact mk a ((h.swap12 hs).swap23 hs) (by ext x; simp only [mem_insert, mem_singleton]; tauto)
    · exact mk b ((h.swap23 hs).swap12 hs) (by ext x; simp only [mem_insert, mem_singleton]; tauto)
    · exact mk a (((h.swap12 hs).swap23 hs).swap12 hs)
        (by ext x; simp only [mem_insert, mem_singleton]; tauto)
    · exact absurd rfl hij

/-- Double counting of pairs in vanishing triples. -/
theorem sum_deg : ∑ e ∈ powersetCard 2 (univ : Finset V), ((TT t r).filter fun T => e ⊆ T).card =
    3 * (TT t r).card := by
  classical
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := powersetCard 2 (univ : Finset V))
    (t := TT t r) (r := fun e T => e ⊆ T)
  refine this.trans ?_
  rw [sum_congr rfl fun T hT => ?_, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨a, b, c, rfl, h1, h2, h3, _⟩ := (mem_filter.1 hT).2
  have h4 : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, h1, h2, h3, rfl⟩
  have : bipartiteBelow (fun e T => e ⊆ T) (powersetCard 2 (univ : Finset V)) {a, b, c} =
      powersetCard 2 {a, b, c} := by
    ext e
    simp only [bipartiteBelow, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact and_comm
  rw [this, card_powersetCard, h4]
  rfl

/-- **Choice of a pair.** Some pair lies in at least three vanishing triples. If there is none
with four, every pair lies in exactly three and the number of sites is odd. -/
theorem exists_pair (hs : ∀ i j, r i j = r j i) (hcard : (powersetCard 2 (univ : Finset V)).card ≤
    (TT t r).card) (h2 : 2 ≤ Fintype.card V) :
    ∃ a b : V, a ≠ b ∧ (4 ≤ (nb t r a b).card ∨ ((nb t r a b).card = 3 ∧ Odd (Fintype.card V) ∧
      ∀ i j, i ≠ j → (nb t r i j).card = 3)) := by
  classical
  by_cases h4 : ∃ a b : V, a ≠ b ∧ 4 ≤ (nb t r a b).card
  · obtain ⟨a, b, h, h'⟩ := h4; exact ⟨a, b, h, Or.inl h'⟩
  push Not at h4
  have hle : ∀ e ∈ powersetCard 2 (univ : Finset V), ((TT t r).filter fun T => e ⊆ T).card ≤ 3 := by
    intro e he
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he).2
    rw [card_above hs hij]
    exact Nat.lt_succ_iff.1 (h4 i j hij)
  have heq := (sum_eq_sum_iff_of_le hle).1 (le_antisymm (sum_le_sum hle) (by
    rw [sum_deg, sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 3 hcard))
  have h3 : ∀ i j, i ≠ j → (nb t r i j).card = 3 := fun i j hij => by
    rw [← card_above hs hij]
    exact heq _ (by simp [mem_powersetCard, card_pair hij])
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  refine ⟨a, b, hab, Or.inr ⟨h3 a b hab, ?_, h3⟩⟩
  -- the graph of vanishing triples through `a` has all degrees three
  let G : SimpleGraph V :=
    { Adj := fun j k => Tt t r a j k
      symm := ⟨fun j k h => h.swap23 hs⟩
      loopless := ⟨fun j h => h.2.2.1 rfl⟩ }
  have hdeg : ∀ j, G.degree j = if j = a then 0 else 3 := by
    intro j
    have h5 : G.neighborFinset j = nb t r a j := by
      ext k; rw [SimpleGraph.mem_neighborFinset]; simp [nb, G]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h5]
    by_cases hj : j = a
    · rw [ite_eq_left hj, card_eq_zero, eq_empty_iff_forall_notMem]
      exact fun k hk => (mem_filter.1 hk).2.1 hj.symm
    · rw [ite_eq_right hj]; exact h3 a j (Ne.symm hj)
  have hev := G.even_card_odd_degree_vertices
  have h6 : (univ.filter fun v => Odd (G.degree v)) = univ.erase a := by
    ext j
    rw [mem_filter, mem_erase, hdeg]
    by_cases hj : j = a
    · simp [hj]
    · simp [hj]; decide
  rw [h6, card_erase_of_mem (mem_univ _), card_univ] at hev
  rcases Nat.even_or_odd (Fintype.card V) with h | h
  · exact absurd hev (Nat.not_even_iff_odd.2 (Nat.Even.sub_odd (by omega) h odd_one))
  · exact h

/-! ### Fourth moments fixed by the correlations -/

/-- `y` is the fourth moment on `a, b, i, j` of every law whose sites include these and `D`. -/
def Good (r : V → V → ℝ) (a b i j : V) (D : Finset V) (y : ℝ) : Prop :=
  ∀ A p, a ∈ A → b ∈ A → i ∈ A → j ∈ A → D ⊆ A → Law r A p → M a b p i j = y

theorem Good.symm {a b i j : V} {D : Finset V} {y : ℝ} (h : Good r a b i j D y) :
    Good r a b j i D y := fun A p ha hb hj hi hD hp => by
  rw [M_symm]; exact h A p ha hb hi hj hD hp

/-- A fourth moment is fixed when one of the vanishing triples lies inside the four sites. -/
theorem good_of_triple (hs : ∀ i j, r i j = r j i) (hd : ∀ i, r i i = t) {a b i j : V}
    (h : i = j ∨ i = a ∨ i = b ∨ j = a ∨ j = b ∨ Tt t r a b i ∨ Tt t r a b j ∨ Tt t r a i j ∨
      Tt t r b i j) : ∃ y, Good r a b i j ∅ y := by
  have hsq := fun (x : V → Bool) (v : V) => sg_mul_self (x v)
  rcases h with rfl | rfl | rfl | rfl | rfl | h | h | h | h
  · refine ⟨r a b, fun A p ha hb hi hj _ hp => ?_⟩
    rw [← hp.corr a ha b hb]
    exact sum_congr rfl fun x _ => by rw [hsq, mul_one]
  · refine ⟨r b j, fun A p ha hb hi hj _ hp => ?_⟩
    rw [← hp.corr b hb j hj]
    exact sum_congr rfl fun x _ => by linear_combination (p x * sg (x b) * sg (x j)) * hsq x i
  · refine ⟨r a j, fun A p ha hb hi hj _ hp => ?_⟩
    rw [← hp.corr a ha j hj]
    exact sum_congr rfl fun x _ => by linear_combination (p x * sg (x a) * sg (x j)) * hsq x i
  · refine ⟨r b i, fun A p ha hb hi hj _ hp => ?_⟩
    rw [← hp.corr b hb i hi]
    exact sum_congr rfl fun x _ => by linear_combination (p x * sg (x b) * sg (x i)) * hsq x j
  · refine ⟨r a i, fun A p ha hb hi hj _ hp => ?_⟩
    rw [← hp.corr a ha i hi]
    exact sum_congr rfl fun x _ => by linear_combination (p x * sg (x a) * sg (x i)) * hsq x j
  · obtain ⟨_, _, _, u, v, w, h⟩ := h
    refine ⟨_, fun A p ha hb hi hj _ hp => (Eq.trans ?_ (hp.fourth hd ha hb hi hj h))⟩
    exact sum_congr rfl fun x _ => by ring
  · obtain ⟨_, _, _, u, v, w, h⟩ := h
    refine ⟨_, fun A p ha hb hi hj _ hp => (Eq.trans ?_ (hp.fourth hd ha hb hj hi h))⟩
    exact sum_congr rfl fun x _ => by ring
  · obtain ⟨_, _, _, u, v, w, h⟩ := h
    refine ⟨_, fun A p ha hb hi hj _ hp => (Eq.trans ?_ (hp.fourth hd ha hi hj hb h))⟩
    exact sum_congr rfl fun x _ => by ring
  · obtain ⟨_, _, _, u, v, w, h⟩ := h
    refine ⟨_, fun A p ha hb hi hj _ hp => (Eq.trans ?_ (hp.fourth hd hb hi hj ha h))⟩
    exact sum_congr rfl fun x _ => by ring

/-- A fourth moment is fixed by a witness `k`. -/
theorem good_of_witness (hs : ∀ i j, r i j = r j i) (hd : ∀ i, r i i = t) {a b i j k : V}
    (h1 : Tt t r a b k) (h2 : Tt t r i j k) : ∃ y, Good r a b i j {k} y := by
  obtain ⟨y1, hy1⟩ := good_of_triple (i := i) (j := k) hs hd
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))
  obtain ⟨y2, hy2⟩ := good_of_triple (i := j) (j := k) hs hd
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))
  obtain ⟨_, _, _, u, v, w, h⟩ := h2
  refine ⟨-(sg u * sg v * (r a b + sg u * sg w * y1 + sg v * sg w * y2)),
    fun A p ha hb hi hj hk hp => ?_⟩
  have hk' : k ∈ A := hk (mem_singleton_self k)
  have h3 := hp.eqn hd ha hb hi hj hk' h
  unfold rho at h3
  rw [hy1 A p ha hb hi hk' (empty_subset _) hp, hy2 A p ha hb hj hk' (empty_subset _) hp] at h3
  have e := sg_mul_self u
  have e' := sg_mul_self v
  linear_combination (sg u * sg v) * h3 - (sg v * sg v * M a b p i j) * e - M a b p i j * e'

open Classical in
/-- The value of a fixed fourth moment, and zero otherwise. -/
noncomputable def val (G : Finset V → ℝ → Prop) : ℝ :=
  if h : ∃ y, G ∅ y then h.choose else if h : ∃ k y, G {k} y then h.choose_spec.choose else 0

theorem val_spec (G : Finset V → ℝ → Prop) (h : (∃ y, G ∅ y) ∨ ∃ k y, G {k} y) :
    ∃ D : Finset V, D.card ≤ 1 ∧ ((∃ y, G ∅ y) → D = ∅) ∧ G D (val G) := by
  classical
  by_cases h1 : ∃ y, G ∅ y
  · refine ⟨∅, by simp, fun _ => rfl, ?_⟩
    simp only [val, dite_eq_left h1]
    exact h1.choose_spec
  · have h2 := h.resolve_left h1
    refine ⟨{h2.choose}, by simp, fun h => absurd h h1, ?_⟩
    simp only [val, dite_eq_right h1, dite_eq_left h2]
    exact h2.choose_spec.choose_spec

/-! ### Conclusion -/

set_option maxHeartbeats 1000000 in
/-- **Local obstruction.** -/
theorem obstruction (hs : ∀ i j, r i j = r j i) (hd : ∀ i, r i i = t) (ht : 0 < t)
    (hlt : ∀ i j, i ≠ j → |r i j| < t) (h6 : 6 ≤ Fintype.card V) (h9 : Fintype.card V ≤ 9)
    (hlaw : ∀ A : Finset V, A.card < Fintype.card V → ∃ p, Law r A p) : ¬ Full t r := by
  classical
  intro hfull
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a, b, hab, hch⟩ := exists_pair hs (card_TT hs hd ht hlt hfull) (by omega)
  -- the sites outside every vanishing triple through `a, b`
  let U : Finset V := (univ.erase a).erase b \ nb t r a b
  have hU : ∀ k, k ∈ U ↔ k ≠ a ∧ k ≠ b ∧ ¬ Tt t r a b k := by
    intro k
    simp only [U, nb, mem_sdiff, mem_erase, mem_filter, mem_univ, true_and, and_true]
    tauto
  have hUc : U.card = Fintype.card V - 2 - (nb t r a b).card := by
    rw [card_sdiff_of_subset, card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ]
    · omega
    · intro k hk
      have := (mem_filter.1 hk).2
      exact mem_erase.2 ⟨this.2.2.1.symm, mem_erase.2 ⟨this.2.1.symm, mem_univ _⟩⟩
  have hU3 : 3 ≤ U.card → Fintype.card V = 9 := by
    intro h
    rcases hch with h' | ⟨h', ⟨m, hm⟩, _⟩ <;> omega
  have hU2 : 2 ≤ U.card → 7 ≤ Fintype.card V := by
    intro h
    rcases hch with h' | ⟨h', ⟨m, hm⟩, _⟩ <;> omega
  let F1 : V → V → Prop := fun i j => ∃ y, Good r a b i j ∅ y
  let F2 : V → V → Prop := fun i j => ∃ k y, Good r a b i j {k} y
  have hF1U : ∀ i j, ¬ F1 i j → i ≠ j ∧ i ∈ U ∧ j ∈ U := by
    intro i j h
    have := mt (good_of_triple (a := a) (b := b) (i := i) (j := j) hs hd) h
    simp only [not_or] at this
    exact ⟨this.1, (hU i).2 ⟨this.2.1, this.2.2.1, this.2.2.2.2.2.1⟩,
      (hU j).2 ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.2.1⟩⟩
  let u : V → V → ℝ := fun i j => val (Good r a b i j)
  have hGsymm : ∀ i j, Good r a b i j = Good r a b j i := fun i j => by
    funext D y; exact propext ⟨Good.symm, Good.symm⟩
  have husymm : ∀ i j, u i j = u j i := fun i j => congrArg val (hGsymm i j)
  have hF1s : ∀ i j, F1 i j → F1 j i := fun i j ⟨y, h⟩ => ⟨y, h.symm⟩
  have hF2s : ∀ i j, F2 i j → F2 j i := fun i j ⟨k, y, h⟩ => ⟨k, y, h.symm⟩
  -- the equation holds when all three moments are fixed
  have heq : ∀ i j k α β γ, i ≠ j → i ≠ k → j ≠ k → rho t r i j k α β γ = 0 → (F1 i j ∨ F2 i j) → (F1 i k ∨ F2 i k) →
      (F1 j k ∨ F2 j k) → rho (r a b) u i j k α β γ = 0 := by
    intro i j k α β γ hij hik hjk h h12 h13 h23
    obtain ⟨D1, c1, e1, g1⟩ := val_spec _ h12
    obtain ⟨D2, c2, e2, g2⟩ := val_spec _ h13
    obtain ⟨D3, c3, e3, g3⟩ := val_spec _ h23
    set A : Finset V := {a, b, i, j, k} ∪ (D1 ∪ (D2 ∪ D3)) with hA
    have hcard : A.card < Fintype.card V := by
      have b1 : A.card ≤ 5 + (D1.card + (D2.card + D3.card)) :=
        (card_union_le _ _).trans (add_le_add card_le_five ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _)))
      have z : ∀ {D : Finset V} {i j : V}, (F1 i j → D = ∅) → F1 i j → D.card = 0 :=
        fun h h' => by rw [h h', card_empty]
      have two : ∀ {i j : V}, ¬ F1 i j → 2 ≤ U.card := fun {i j} h => by
        obtain ⟨h1, h2, h3⟩ := hF1U i j h
        exact one_lt_card.2 ⟨i, h2, j, h3, h1⟩
      have three : i ∈ U → j ∈ U → k ∈ U → Fintype.card V = 9 := fun a1 a2 a3 => by
        refine hU3 ?_
        rw [← card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩]
        refine card_le_card fun x hx => ?_
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      by_cases f1 : F1 i j <;> by_cases f2 : F1 i k <;> by_cases f3 : F1 j k
      · have := z e1 f1; have := z e2 f2; have := z e3 f3; omega
      · have := z e1 f1; have := z e2 f2; have := hU2 (two f3); omega
      · have := z e1 f1; have := z e3 f3; have := hU2 (two f2); omega
      · have := three (hF1U _ _ f2).2.1 (hF1U _ _ f3).2.1 (hF1U _ _ f3).2.2; omega
      · have := z e2 f2; have := z e3 f3; have := hU2 (two f1); omega
      · have := three (hF1U _ _ f1).2.1 (hF1U _ _ f1).2.2 (hF1U _ _ f3).2.2; omega
      · have := three (hF1U _ _ f1).2.1 (hF1U _ _ f1).2.2 (hF1U _ _ f2).2.2; omega
      · have := three (hF1U _ _ f1).2.1 (hF1U _ _ f1).2.2 (hF1U _ _ f2).2.2; omega
    obtain ⟨p, hp⟩ := hlaw A hcard
    have m : ∀ x ∈ ({a, b, i, j, k} : Finset V), x ∈ A := fun x hx => mem_union_left _ hx
    have ha := m a (by simp); have hb := m b (by simp); have hi := m i (by simp)
    have hj := m j (by simp); have hk := m k (by simp)
    have s1 : D1 ⊆ A := subset_union_left.trans subset_union_right
    have s2 : D2 ⊆ A := (subset_union_left.trans subset_union_right).trans subset_union_right
    have s3 : D3 ⊆ A := (subset_union_right.trans subset_union_right).trans subset_union_right
    have := hp.eqn hd ha hb hi hj hk h
    unfold rho at this ⊢
    rw [g1 A p ha hb hi hj s1 hp, g2 A p ha hb hi hk s2 hp, g3 A p ha hb hj hk s3 hp] at this
    exact this
  -- a completed table of moments gives a second solution
  have fin : ∀ w : V → V → ℝ, (∀ i j, w i j = w j i) → (∀ i, w i i = r a b) → w a b = t →
      (∀ i j k α β γ, i ≠ j → i ≠ k → j ≠ k → rho t r i j k α β γ = 0 →
        rho (r a b) w i j k α β γ = 0) → False := by
    intro w h1 h2 h3 h4
    obtain ⟨c, hc⟩ := hfull (fun i j => t * w i j - r a b * r i j) 0
      (fun i j => by simp only [h1 i j, hs i j]) (fun i => by simp only [h2, hd]; ring)
      fun i j k α β γ h => by
        by_cases hdeg : i = j ∨ i = k ∨ j = k
        · exact degenerate hs hd ht hlt (fun i j => by simp only [h1 i j, hs i j])
            (fun i => by simp only [h2, hd]; ring) hdeg h
        · push Not at hdeg
          have h5 := h4 i j k α β γ hdeg.1 hdeg.2.1 hdeg.2.2 h
          unfold rho at h h5 ⊢
          linear_combination t * h5 - r a b * h
    have h5 := hc a a
    simp only [h2, hd] at h5
    have h6 : c = 0 := by
      have : c * t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right ht.ne'
    have h7 := hc a b
    simp only [h3, h6, zero_mul] at h7
    obtain ⟨h8, h9⟩ := abs_lt.1 (hlt a b hab)
    nlinarith
  have hdiag : ∀ i, u i i = r a b := by
    intro i
    have hg := good_of_triple (a := a) (b := b) (i := i) (j := i) hs hd (Or.inl rfl)
    obtain ⟨D, _, e, g⟩ := val_spec _ (Or.inl hg)
    obtain ⟨p, hp⟩ := hlaw {a, b, i} (card_le_three.trans_lt (by omega))
    have ha : a ∈ ({a, b, i} : Finset V) := by simp
    have hb : b ∈ ({a, b, i} : Finset V) := by simp
    have hi : i ∈ ({a, b, i} : Finset V) := by simp
    rw [← hp.corr a ha b hb]
    refine (g _ p ha hb hi hi (by rw [e hg]; exact empty_subset _) hp).symm.trans ?_
    exact sum_congr rfl fun x _ => by rw [sg_mul_self, mul_one]
  have huab : u a b = t := by
    have hg := good_of_triple (a := a) (b := b) (i := a) (j := b) hs hd (Or.inr (Or.inl rfl))
    obtain ⟨D, _, e, g⟩ := val_spec _ (Or.inl hg)
    obtain ⟨p, hp⟩ := hlaw {a, b} (card_le_two.trans_lt (by omega))
    have ha : a ∈ ({a, b} : Finset V) := by simp
    have hb : b ∈ ({a, b} : Finset V) := by simp
    refine (g _ p ha hb ha hb (by rw [e hg]; exact empty_subset _) hp).symm.trans ?_
    rw [← hp.mass hd ha]
    refine sum_congr rfl fun x _ => ?_
    linear_combination (p x * sg (x b) * sg (x b)) * sg_mul_self (x a) + p x * sg_mul_self (x b)
  by_cases hall : ∀ i j k α β γ, i ≠ j → i ≠ k → j ≠ k → rho t r i j k α β γ = 0 →
      (F1 i j ∨ F2 i j) ∧ (F1 i k ∨ F2 i k) ∧ (F1 j k ∨ F2 j k)
  · exact fin u husymm hdiag huab fun i j k α β γ h1 h2 h3 h =>
      let ⟨f1, f2, f3⟩ := hall i j k α β γ h1 h2 h3 h
      heq i j k α β γ h1 h2 h3 h f1 f2 f3
  -- a vanishing triple with an unfixed pair consists of the three sites of `U`
  have thirds : ∀ {i j k}, ¬ (F1 i j ∨ F2 i j) → Tt t r i j k → k ∈ U := by
    intro i j k hn h
    refine (hU k).2 ⟨?_, ?_, fun h' => hn (Or.inr ?_)⟩
    · rintro rfl
      exact hn (Or.inl (good_of_triple hs hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ((h.swap23 hs).swap12 hs)))))))))))
    · rintro rfl
      exact hn (Or.inl (good_of_triple hs hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ((h.swap23 hs).swap12 hs)))))))))))
    · obtain ⟨y, hy⟩ := good_of_witness hs hd h' h
      exact ⟨k, y, hy⟩
  have loc : ∀ {i j k}, ¬ (F1 i j ∨ F2 i j) → Tt t r i j k → ({i, j, k} : Finset V) = U := by
    intro i j k hn h
    obtain ⟨hij, hi, hj⟩ := hF1U i j fun h => hn (Or.inl h)
    have hk := thirds hn h
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [card_eq_three.2 ⟨i, j, k, hij, h.2.1, h.2.2.1, rfl⟩]
      by_contra h4
      rcases hch with h' | ⟨h', _, h3⟩
      · omega
      · have h5 : nb t r i j ⊆ (U.erase i).erase j := fun l hl => by
          have := (mem_filter.1 hl).2
          exact mem_erase.2 ⟨this.2.2.1.symm, mem_erase.2 ⟨this.2.1.symm, thirds hn this⟩⟩
        have h6 := card_le_card h5
        rw [h3 i j hij, card_erase_of_mem (mem_erase.2 ⟨hij.symm, hj⟩), card_erase_of_mem hi] at h6
        omega
  obtain ⟨i0, j0, k0, α, β, γ, hij, hik, hjk, h0, hn⟩ : ∃ i j k α β γ, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      rho t r i j k α β γ = 0 ∧ ¬ (F1 i j ∨ F2 i j) := by
    push Not at hall
    obtain ⟨i, j, k, α, β, γ, h1, h2, h3, h, h'⟩ := hall
    by_cases f1 : F1 i j ∨ F2 i j
    · by_cases f2 : F1 i k ∨ F2 i k
      · have f3 := h' f1 f2
        exact ⟨j, k, i, β, γ, α, h3, h1.symm, h2.symm,
          (rho_swap23 hs _ _ _ _ _ _).trans ((rho_swap12 hs _ _ _ _ _ _).trans h),
          fun h => h.elim f3.1 f3.2⟩
      · exact ⟨i, k, j, α, γ, β, h2, h1, h3.symm, (rho_swap23 hs _ _ _ _ _ _).trans h, f2⟩
    · exact ⟨i, j, k, α, β, γ, h1, h2, h3, h, f1⟩
  have hU0 := loc hn ⟨hij, hik, hjk, α, β, γ, h0⟩
  have hpair : ∀ {i j : V}, ({i, j} : Finset V) = {i0, j0} → (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) := by
    intro i j e
    have h1 : i ∈ ({i0, j0} : Finset V) := e ▸ by simp
    have h2 : j ∈ ({i0, j0} : Finset V) := e ▸ by simp
    have h3 : i0 ∈ ({i, j} : Finset V) := e ▸ by simp
    have h4 : j0 ∈ ({i, j} : Finset V) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
    rcases h1 with rfl | rfl
    · rcases h4 with h4 | h4
      · exact absurd h4.symm hij
      · exact Or.inl ⟨rfl, h4.symm⟩
    · rcases h3 with h3 | h3
      · exact absurd h3 hij
      · exact Or.inr ⟨rfl, h3.symm⟩
  have hfix : ∀ {i j : V}, (F1 i j ∨ F2 i j) → ({i, j} : Finset V) ≠ {i0, j0} := by
    intro i j h e
    rcases hpair e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn h
    · exact hn (h.imp (hF1s _ _) (hF2s _ _))
  let z : ℝ := -(sg α * sg β * (r a b + sg α * sg γ * u i0 k0 + sg β * sg γ * u j0 k0))
  let w : V → V → ℝ := fun i j => if ({i, j} : Finset V) = {i0, j0} then z else u i j
  have hws : ∀ i j, w i j = w j i := fun i j => by simp only [w, pair_comm i j, husymm i j]
  have hw : ∀ {i j : V}, ({i, j} : Finset V) ≠ {i0, j0} → w i j = u i j := fun h => ite_eq_right h
  have hw0 : w i0 j0 = z := ite_eq_left rfl
  have row0 : rho (r a b) w i0 j0 k0 α β γ = 0 := by
    unfold rho
    rw [hw0, hw (i := i0) (j := k0) fun e => ?_, hw (i := j0) (j := k0) fun e => ?_]
    · have e := sg_mul_self α
      have e' := sg_mul_self β
      simp only [z]
      set S := r a b + sg α * sg γ * u i0 k0 + sg β * sg γ * u j0 k0 with hS
      have : r a b = S - sg α * sg γ * u i0 k0 - sg β * sg γ * u j0 k0 := by rw [hS]; ring
      rw [this]
      linear_combination (-(sg β * sg β * S)) * e - S * e'
    · rcases hpair e with ⟨h, _⟩ | ⟨_, h⟩
      · exact hij h.symm
      · exact hik h.symm
    · rcases hpair e with ⟨_, h⟩ | ⟨h, _⟩
      · exact hjk h.symm
      · exact hij h
  refine fin w hws (fun i => ?_) ?_ fun i j k α' β' γ' h1 h2 h3 h => ?_
  · rw [hw fun e => ?_, hdiag]
    rcases hpair e with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hij (h.symm.trans h')
    · exact hij (h'.symm.trans h)
  · rw [hw (hfix (Or.inl (good_of_triple hs hd (Or.inr (Or.inl rfl))))), huab]
  · by_cases f1 : F1 i j ∨ F2 i j
    · by_cases f2 : F1 i k ∨ F2 i k
      · by_cases f3 : F1 j k ∨ F2 j k
        · have := heq i j k α' β' γ' h1 h2 h3 h f1 f2 f3
          unfold rho at this ⊢
          rw [hw (hfix f1), hw (hfix f2), hw (hfix f3)]
          exact this
        · have e := loc f3 ⟨h3, h1.symm, h2.symm, β', γ', α',
            (rho_swap23 hs _ _ _ _ _ _).trans ((rho_swap12 hs _ _ _ _ _ _).trans h)⟩
          have e' : ({i, j, k} : Finset V) = {j, k, i} := by
            rw [pair_comm k i, insert_comm j i]
          exact (same_row hs hlt hij hik hjk (e'.trans (e.trans hU0.symm)) h1 h2 h3 h0 h _
            hws).trans row0
      · have e := loc f2 ⟨h2, h1, h3.symm, α', γ', β', (rho_swap23 hs _ _ _ _ _ _).trans h⟩
        have e' : ({i, j, k} : Finset V) = {i, k, j} := by rw [pair_comm j k]
        exact (same_row hs hlt hij hik hjk (e'.trans (e.trans hU0.symm)) h1 h2 h3 h0 h _
          hws).trans row0
    · have e := loc f1 ⟨h1, h2, h3, α', β', γ', h⟩
      exact (same_row hs hlt hij hik hjk (e.trans hU0.symm) h1 h2 h3 h0 h _ hws).trans row0

end NineSites.Mom
