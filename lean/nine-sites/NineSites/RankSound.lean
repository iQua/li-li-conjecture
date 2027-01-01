import NineSites.Rank
import NineSites.RankRule
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

/-! # The elimination computes ranks -/
namespace NineSites.Topo
open Finset Module

abbrev V37 := Fin 37 → ℝ

/-- A coordinate. -/
def pr (i : Fin 37) : Dual ℝ V37 := LinearMap.proj i

theorem pr_apply (i : Fin 37) (X : V37) : pr i X = X i := rfl

/-- The functional with the given coefficients. -/
noncomputable def fn (v : Array Int) : Dual ℝ V37 := ∑ i : Fin 37, (v.getD i 0 : ℝ) • pr i

theorem fn_apply (v : Array Int) (X : V37) : fn v X = ∑ i : Fin 37, (v.getD i 0 : ℝ) * X i := by
  simp [fn, LinearMap.sum_apply, pr_apply]

theorem smul_app (a : ℝ) (f : Dual ℝ V37) (X : V37) : (a • f) X = a * f X := rfl

theorem add_app (f g : Dual ℝ V37) (X : V37) : (f + g) X = f X + g X := rfl

theorem sub_app (f g : Dual ℝ V37) (X : V37) : (f - g) X = f X - g X := rfl

theorem fn_nil : fn #[] = 0 := by
  simp [fn]

theorem fn_congr {v w : Array Int} (h : ∀ i < 37, v.getD i 0 = w.getD i 0) : fn v = fn w := by
  unfold fn; exact sum_congr rfl fun i _ => by rw [h i i.isLt]

theorem getD_set (v : Array Int) (c : ℕ) (a : Int) (i : ℕ) :
    (v.setIfInBounds c a).getD i 0 = if i = c ∧ c < v.size then a else v.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : c = i
  · subst h
    by_cases h2 : c < v.size
    · simp [h2]
    · simp [h2]
  · have h' : ¬ i = c := fun e => h e.symm
    simp [h, h']

/-- The functional of a sparse vector. -/
noncomputable def fnL (l : List (ℕ × ℤ)) : Dual ℝ V37 :=
  (l.map fun p => if h : p.1 < 37 then (p.2 : ℝ) • pr (⟨p.1, h⟩ : Fin 37)
    else 0).sum

theorem fnL_cons {i : ℕ} (hi : i < 37) (q : ℤ) (l : List (ℕ × ℤ)) : fnL ((i, q) :: l) =
    (q : ℝ) • pr (⟨i, hi⟩ : Fin 37) + fnL l := by
  simp [fnL, hi]

/-- The functional of a pivot row. -/
noncomputable def fnP (c : ℕ) (p : Piv) : Dual ℝ V37 := fnL ((c, p.a) :: p.l)

theorem fn_modify (v : Array Int) (hv : v.size = 37) {i : ℕ} (hi : i < 37) (f : Int → Int) :
    fn (v.modify i f) = fn v + ((f (v.getD i 0) - v.getD i 0 : ℤ) : ℝ) •
      pr (⟨i, hi⟩ : Fin 37) := by
  have h : ∀ j < 37, (v.modify i f).getD j 0 = if j = i then f (v.getD i 0) else v.getD j 0 := by
    intro j hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?]
    by_cases e : i = j
    · subst e; simp [hv, hi]
    · have e' : ¬ j = i := fun h => e h.symm
      simp [e, e']
  unfold fn
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single (⟨i, hi⟩ : Fin 37)]
  · rw [h i hi, ite_eq_left rfl]
    refine LinearMap.ext fun X => ?_
    rw [sub_app, smul_app, smul_app, smul_app]; push_cast; ring
  · intro j _ hj
    rw [h j j.isLt, ite_eq_right (fun e => hj (Fin.ext e)), sub_self]
  · exact fun h => absurd (mem_univ _) h

theorem subtract_spec (b : ℤ) : ∀ (l : List (ℕ × ℤ)) (v : Array Int), v.size = 37 →
    (∀ p ∈ l, p.1 < 37) → (subtract b l v).size = 37 ∧ fn (subtract b l v) = fn v - (b : ℝ) • fnL l ∧
      ∀ i, (∀ p ∈ l, p.1 ≠ i) → (subtract b l v).getD i 0 = v.getD i 0
  | [], v, hv, _ => ⟨hv, by simp [subtract, fnL], fun _ _ => rfl⟩
  | (i, q) :: l, v, hv, hl => by
    have hi : i < 37 := hl _ List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := subtract_spec b l (v.modify i (· - b * q)) (by simpa using hv)
      fun p hp => hl p (List.mem_cons_of_mem _ hp)
    refine ⟨h1, ?_, fun j hj => ?_⟩
    · rw [subtract, h2, fn_modify v hv hi, fnL_cons hi, smul_add, smul_smul]
      have : ((v.getD i 0 - b * q - v.getD i 0 : ℤ) : ℝ) = -((b : ℝ) * q) := by push_cast; ring
      rw [this]
      refine LinearMap.ext fun X => ?_
      simp only [add_app, sub_app, smul_app]; ring
    · rw [subtract, h3 j fun p hp => hj p (List.mem_cons_of_mem _ hp)]
      have e : i ≠ j := hj _ List.mem_cons_self
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
      simp [e]

theorem entries_spec (v : Array Int) : ∀ n c : ℕ, c + n = 37 →
    (∀ p ∈ entries v n c, c ≤ p.1 ∧ p.1 < 37) ∧
      fnL (entries v n c) = ∑ i : Fin 37, (if c ≤ i.val then (v.getD i 0 : ℝ) else 0) •
        pr i
  | 0, c, hc => by
    refine ⟨fun p hp => absurd hp (by simp [entries]), ?_⟩
    rw [sum_eq_zero fun i _ => ?_]
    · simp [entries, fnL]
    · rw [ite_eq_right (by have := i.isLt; omega), zero_smul]
  | n + 1, c, hc => by
    have hc' : c < 37 := by omega
    obtain ⟨h1, h2⟩ := entries_spec v n (c + 1) (by omega)
    have h3 : ∑ i : Fin 37, (if c ≤ i.val then (v.getD i 0 : ℝ) else 0) •
        pr i = (v.getD c 0 : ℝ) •
          pr (⟨c, hc'⟩ : Fin 37) + fnL (entries v n (c + 1)) := by
      rw [h2, ← sub_eq_iff_eq_add, ← sum_sub_distrib, sum_eq_single (⟨c, hc'⟩ : Fin 37)]
      · simp
      · intro i _ hi
        have : i.val ≠ c := fun e => hi (Fin.ext e)
        by_cases h : c ≤ i.val
        · rw [ite_eq_left h, ite_eq_left (by omega), sub_self]
        · rw [ite_eq_right h, ite_eq_right (by omega), sub_self]
      · exact fun h => absurd (mem_univ _) h
    unfold entries
    dsimp only
    by_cases hq : v.getD c 0 = 0
    · rw [ite_eq_left hq]
      refine ⟨fun p hp => ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩, ?_⟩
      rw [h3, hq]; simp
    · rw [ite_eq_right hq]
      refine ⟨fun p hp => ?_, by rw [h3, fnL_cons hc']⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨le_rfl, hc'⟩
      · exact ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩

/-- The span of the pivot rows. -/
def Sp (T : Array Piv) : Submodule ℝ (Dual ℝ V37) :=
  Submodule.span ℝ (Set.range fun c : Fin 37 => fnP c (T.getD c ⟨0, []⟩))

theorem mem_sp (T : Array Piv) {c : ℕ} (h : c < 37) : fnP c (T.getD c ⟨0, []⟩) ∈ Sp T :=
  Submodule.subset_span ⟨⟨c, h⟩, rfl⟩

/-- The other entries of a pivot row come after the pivot. -/
def Tri (T : Array Piv) : Prop := ∀ c < 37, ∀ p ∈ (T.getD c ⟨0, []⟩).l, c < p.1 ∧ p.1 < 37

theorem reduce_spec {T : Array Piv} (hT : Tri T) : ∀ (n c : ℕ) (v : Array Int),
    v.size = 37 → c + n = 37 → (∀ i < c, v.getD i 0 = 0) →
      match reduce T n c v with
      | none => fn v ∈ Sp T
      | some (c', p) => c' < 37 ∧ (T.getD c' ⟨0, []⟩).a = 0 ∧ p.a ≠ 0 ∧
          (∀ q ∈ p.l, c' < q.1 ∧ q.1 < 37) ∧ ∃ a : ℝ, a ≠ 0 ∧ a • fn v - fnP c' p ∈ Sp T
  | 0, c, v, hv, hc, h0 => by
    have : fn v = 0 := by
      rw [← fn_nil]; exact fn_congr fun i hi => by rw [h0 i (by omega)]; simp
    show fn v ∈ Sp T
    rw [this]; exact zero_mem _
  | n + 1, c, v, hv, hc, h0 => by
    have hc' : c < 37 := by omega
    -- one step with a pivot row
    have next : ∀ {w : Array Int} {a b : ℤ}, a ≠ 0 → w.size = 37 → (∀ i, w.getD i 0 = a * v.getD i 0) →
        a * v.getD c 0 = b * (T.getD c ⟨0, []⟩).a →
        match reduce T n (c + 1) (subtract b (T.getD c ⟨0, []⟩).l (w.setIfInBounds c 0)) with
        | none => fn v ∈ Sp T
        | some (c', p) => c' < 37 ∧ (T.getD c' ⟨0, []⟩).a = 0 ∧ p.a ≠ 0 ∧
          (∀ q ∈ p.l, c' < q.1 ∧ q.1 < 37) ∧ ∃ a : ℝ, a ≠ 0 ∧ a • fn v - fnP c' p ∈ Sp T := by
      intro w a b ha hw hwv hab
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have hset : w.setIfInBounds c 0 = w.modify c fun _ => 0 := by
        apply Array.ext
        · simp
        · intro i h1 h2
          rw [Array.getElem_setIfInBounds, Array.getElem_modify]
      obtain ⟨g1, g2, g3⟩ := subtract_spec b (T.getD c ⟨0, []⟩).l (w.setIfInBounds c 0)
        (by simpa using hw) fun p hp => (hT c hc' p hp).2
      have hwa : fn w = (a : ℝ) • fn v := by
        unfold fn
        rw [smul_sum]
        exact sum_congr rfl fun i _ => by rw [hwv, smul_smul]; push_cast; rfl
      have e : fn (subtract b (T.getD c ⟨0, []⟩).l (w.setIfInBounds c 0)) =
          (a : ℝ) • fn v - (b : ℝ) • fnP c (T.getD c ⟨0, []⟩) := by
        rw [g2, hset, fn_modify w hw hc', hwa, fnP, fnL_cons hc', smul_add, smul_smul, hwv c, hab]
        refine LinearMap.ext fun X => ?_
        simp only [add_app, sub_app, smul_app]; push_cast; ring
      have hp := Submodule.smul_mem _ (b : ℝ) (mem_sp T hc')
      have hz : ∀ i < c + 1, (subtract b (T.getD c ⟨0, []⟩).l (w.setIfInBounds c 0)).getD i 0 = 0 := by
        intro i hi
        rw [g3 i fun p hp e => by have := (hT c hc' p hp).1; omega, getD_set]
        split_ifs with h
        · rfl
        · rw [hwv]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
          · rw [h0 i h1, mul_zero]
          · exact absurd ⟨rfl, by omega⟩ h
      have h1 := reduce_spec hT n (c + 1) _ g1 (by omega) hz
      generalize subtract b (T.getD c ⟨0, []⟩).l (w.setIfInBounds c 0) = w' at e h1 ⊢
      cases h2 : reduce T n (c + 1) w' with
      | none =>
        rw [h2] at h1
        change fn w' ∈ Sp T at h1
        have h3 := add_mem h1 hp
        rw [e, sub_add_cancel] at h3
        exact (Submodule.smul_mem_iff _ ha').1 h3
      | some r =>
        obtain ⟨c', p⟩ := r
        rw [h2] at h1
        obtain ⟨g1, g2, g3, g4, a', ha1, g6⟩ := h1
        refine ⟨g1, g2, g3, g4, a' * a, mul_ne_zero ha1 ha', ?_⟩
        have h3 := add_mem g6 (Submodule.smul_mem _ a' hp)
        have h4 : a' • fn w' - fnP c' p + a' • (b : ℝ) • fnP c (T.getD c ⟨0, []⟩) =
            (a' * a) • fn v - fnP c' p := by
          rw [e, smul_sub, smul_smul]; abel
        rwa [h4] at h3
    unfold reduce
    dsimp only
    by_cases hb : v.getD c 0 = 0
    · rw [ite_eq_left hb]
      refine reduce_spec hT n (c + 1) v hv (by omega) fun i hi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      exacts [h0 i h, hb]
    rw [ite_eq_right hb]
    by_cases ha : (T.getD c ⟨0, []⟩).a = 0
    · rw [ite_eq_left ha]
      obtain ⟨h1, h2⟩ := entries_spec v n (c + 1) (by omega)
      refine ⟨hc', ha, hb, fun q hq => ⟨by have := (h1 q hq).1; omega, (h1 q hq).2⟩, 1, one_ne_zero, ?_⟩
      have : fnP c ⟨v.getD c 0, entries v n (c + 1)⟩ = fn v := by
        rw [fnP, fnL_cons hc', h2, fn]
        refine LinearMap.ext fun X => ?_
        rw [add_app, smul_app, LinearMap.sum_apply, LinearMap.sum_apply, ← eq_sub_iff_add_eq,
          ← sum_sub_distrib, sum_eq_single (⟨c, hc'⟩ : Fin 37)]
        · rw [ite_eq_right (by simp), smul_app, smul_app]; ring
        · intro i _ hi
          have hne : i.val ≠ c := fun e => hi (Fin.ext e)
          by_cases h : c + 1 ≤ i.val
          · rw [ite_eq_left h, sub_self]
          · rw [ite_eq_right h, h0 i (by omega)]; simp
        · exact fun h => absurd (mem_univ _) h
      rw [this, one_smul, sub_self]; exact zero_mem _
    rw [ite_eq_right ha]
    by_cases h1 : (T.getD c ⟨0, []⟩).a = 1
    · rw [ite_eq_left h1]
      exact next (a := 1) one_ne_zero hv (fun i => (one_mul _).symm) (by rw [h1, one_mul, mul_one])
    rw [ite_eq_right h1]
    by_cases hd : v.getD c 0 % (T.getD c ⟨0, []⟩).a = 0
    · rw [ite_eq_left hd]
      exact next (a := 1) one_ne_zero hv (fun i => (one_mul _).symm)
        (by rw [one_mul, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd)])
    · rw [ite_eq_right hd]
      set p := (T.getD c ⟨0, []⟩).a with hp
      have h1 : ((Int.gcd p (v.getD c 0) : ℕ) : ℤ) ∣ p := Int.gcd_dvd_left ..
      have h2 : ((Int.gcd p (v.getD c 0) : ℕ) : ℤ) ∣ v.getD c 0 := Int.gcd_dvd_right ..
      have h0 : ((Int.gcd p (v.getD c 0) : ℕ) : ℤ) ≠ 0 := fun e => by
        rw [e, zero_dvd_iff] at h1; exact ha h1
      refine next (a := p / (Int.gcd p (v.getD c 0) : ℕ)) (fun e => ha ?_) (by simpa using hv)
        (fun i => ?_) ?_
      · rw [← Int.ediv_mul_cancel h1, e, zero_mul]
      swap
      · obtain ⟨r, hr⟩ := h1
        obtain ⟨s, hs⟩ := h2
        rw [Int.ediv_eq_of_eq_mul_right h0 hr, Int.ediv_eq_of_eq_mul_right h0 hs]
        conv_lhs => rw [hs]
        conv_rhs => rw [hr]
        ring
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?]
      rcases h : v[i]? with _ | x <;> simp [h]

/-! ### All rows -/

/-- `T` has `n` pivot rows and spans the vectors in `Q`. -/
structure Elim (vs : Array (Array Int)) (Q : Set ℕ) (T : Array Piv) (n : ℕ) : Prop where
  size : T.size = 37
  tri : Tri T
  nil : ∀ c < 37, (T.getD c ⟨0, []⟩).a = 0 → fnP c (T.getD c ⟨0, []⟩) = 0
  card : ((univ : Finset (Fin 37)).filter fun c : Fin 37 => (T.getD c ⟨0, []⟩).a ≠ 0).card = n
  up : ∀ q ∈ Q, fn (vs.getD q #[]) ∈ Sp T
  low : Sp T ≤ Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q)

theorem elim_nil (vs : Array (Array Int)) : Elim vs ∅ noPivots 0 := by
  have h : ∀ c, noPivots.getD c ⟨0, []⟩ = ⟨0, []⟩ := fun c => by
    unfold noPivots
    by_cases h : c < 37 <;> simp [Array.getD, h]
  have h0 : ∀ c, c < 37 → fnP c ⟨0, []⟩ = 0 := fun c hc => by
    rw [fnP, fnL_cons hc]; simp [fnL]
  refine ⟨by simp [noPivots], fun c _ p hp => by rw [h] at hp; exact absurd hp (by simp),
    fun c hc _ => by rw [h, h0 c hc], ?_,
    fun q hq => absurd hq (Set.notMem_empty _), ?_⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c _ h2; exact h2 (by rw [h])
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    show fnP c (noPivots.getD c ⟨0, []⟩) ∈ _
    rw [h, h0 c c.isLt]; exact zero_mem _

theorem getD_setT (T : Array Piv) (c : ℕ) (a : Piv) (i : ℕ) (hc : c < T.size) :
    (T.setIfInBounds c a).getD i ⟨0, []⟩ = if i = c then a else T.getD i ⟨0, []⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : c = i
  · subst h; simp [hc]
  · have h' : ¬ i = c := fun e => h e.symm
    simp [h, h']

theorem Elim.add {vs : Array (Array Int)} {Q : Set ℕ} {T : Array Piv} {n : ℕ}
    (h : Elim vs Q T n) (hs : ∀ q, q < vs.size → (vs.getD q #[]).size = 37) {q : ℕ}
    (hq : q < vs.size) :
    match reduce T 37 0 (vs.getD q #[]) with
    | none => Elim vs (insert q Q) T n
    | some (c, v) => Elim vs (insert q Q) (T.setIfInBounds c v) (n + 1) := by
  have h1 := reduce_spec h.tri 37 0 _ (hs q hq) rfl (fun i hi => absurd hi (Nat.not_lt_zero _))
  cases h2 : reduce T 37 0 (vs.getD q #[]) with
  | none =>
    rw [h2] at h1
    refine ⟨h.size, h.tri, h.nil, h.card, ?_, h.low.trans (Submodule.span_mono
      (Set.image_mono (Set.subset_insert _ _)))⟩
    rintro q' (rfl | hq')
    exacts [h1, h.up q' hq']
  | some r =>
    obtain ⟨c, v⟩ := r
    rw [h2] at h1
    obtain ⟨g1, g3, g4, g5, a, ha, g6⟩ := h1
    have hg : ∀ i, (T.setIfInBounds c v).getD i ⟨0, []⟩ = if i = c then v else T.getD i ⟨0, []⟩ := fun i =>
      getD_setT T c v i (by rw [h.size]; exact g1)
    have hle : Sp T ≤ Sp (T.setIfInBounds c v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      show fnP i (T.getD i ⟨0, []⟩) ∈ _
      by_cases hi : i.val = c
      · rw [h.nil i i.isLt (by rw [hi]; exact g3)]; exact zero_mem _
      · have := mem_sp (T.setIfInBounds c v) i.isLt
        rwa [hg, ite_eq_right hi] at this
    have hv : fnP c v ∈ Sp (T.setIfInBounds c v) := by
      have := mem_sp (T.setIfInBounds c v) g1
      rwa [hg, ite_eq_left rfl] at this
    refine ⟨by simpa using h.size, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      rw [hg] at hj
      split_ifs at hj with e
      · subst e; exact g5 j hj
      · exact h.tri i hi j hj
    · intro i hi
      rw [hg]
      split_ifs with e
      · subst e; exact fun h => absurd h g4
      · exact h.nil i hi
    · have : ((univ : Finset (Fin 37)).filter fun i : Fin 37 => ((T.setIfInBounds c v).getD i ⟨0, []⟩).a ≠ 0) =
          insert ⟨c, g1⟩ ((univ : Finset (Fin 37)).filter fun i : Fin 37 => (T.getD i ⟨0, []⟩).a ≠ 0) := by
        ext i
        rw [mem_filter, mem_insert, mem_filter, hg]
        by_cases e : i.val = c
        · have e' : i = ⟨c, g1⟩ := Fin.ext e
          subst e'
          simp only [ite_eq_left rfl, mem_univ, true_and, true_or, iff_true]
          exact g4
        · have e' : i ≠ ⟨c, g1⟩ := fun h => e (congrArg Fin.val h)
          simp [e, e']
      rw [this, card_insert_of_notMem (by intro hm; exact (mem_filter.1 hm).2 g3), h.card]
    · have h3 : fn (vs.getD q #[]) ∈ Sp (T.setIfInBounds c v) := by
        have h4 := add_mem (hle g6) hv
        rw [sub_add_cancel] at h4
        exact (Submodule.smul_mem_iff _ ha).1 h4
      rintro q' (rfl | hq')
      exacts [h3, hle (h.up q' hq')]
    · have hm : Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q) ≤
          Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' insert q Q) :=
        Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      show fnP i ((T.setIfInBounds c v).getD i ⟨0, []⟩) ∈ _
      rw [hg]
      split_ifs with e
      · rw [e]
        have h4 := Submodule.sub_mem _ (Submodule.smul_mem _ a
          (Submodule.subset_span ⟨q, Set.mem_insert _ _, rfl⟩ : fn (vs.getD q #[]) ∈
            Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' insert q Q))) (hm (h.low g6))
        rwa [sub_sub_cancel] at h4
      · exact hm (h.low (mem_sp T i.isLt))

theorem elim_spec {vs : Array (Array Int)} (hs : ∀ q, q < vs.size → (vs.getD q #[]).size = 37)
    (m : Mask) (k : ℕ) : ∀ (f p : ℕ) (T : Array Piv) (n : ℕ) (r : Array Piv × ℕ),
      p + f = vs.size → (n < k ∨ k = 0) → Elim vs {q | q < p ∧ m.has q = true} T n → elim vs m k f p T n = some r →
        (r.2 < k ∨ k = 0) ∧ Elim vs {q | q < vs.size ∧ m.has q = true} r.1 r.2
  | 0, p, T, n, r, hp, hn, hg, h => by
    simp only [elim, Option.some.injEq] at h
    subst h
    rw [← hp]; exact ⟨hn, hg⟩
  | f + 1, p, T, n, r, hp, hn, hg, h => by
    unfold elim at h
    by_cases hm : m.has p = true
    · rw [ite_eq_left hm] at h
      have h1 := hg.add hs (show p < vs.size by omega)
      have e : insert p {q | q < p ∧ m.has q = true} = {q | q < p + 1 ∧ m.has q = true} := by
        ext q
        simp only [Set.mem_insert_iff, Set.mem_setOf_eq]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          exacts [⟨by omega, hm⟩, ⟨by omega, h2⟩]
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
          exacts [Or.inr ⟨h, h2⟩, Or.inl h]
      cases h2 : reduce T 37 0 (vs.getD p #[]) with
      | none =>
        rw [h2] at h h1
        rw [e] at h1
        exact elim_spec hs m k f (p + 1) T n r (by omega) hn h1 h
      | some x =>
        obtain ⟨c, v⟩ := x
        rw [h2] at h h1
        rw [e] at h1
        dsimp only at h
        by_cases hk : k ≤ n + 1
        · rw [ite_eq_left hk] at h; exact absurd h (by simp)
        · rw [ite_eq_right hk] at h
          exact elim_spec hs m k f (p + 1) _ (n + 1) r (by omega) (by omega) h1 h
    · rw [ite_eq_right hm] at h
      have e : {q | q < p + 1 ∧ m.has q = true} = {q | q < p ∧ m.has q = true} := by
        ext q
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
          exacts [h, absurd h2 hm]
        · exact fun ⟨h1, h2⟩ => ⟨by omega, h2⟩
      exact elim_spec hs m k f (p + 1) T n r (by omega) hn (by rw [e]; exact hg) h

theorem Elim.finrank_le {vs : Array (Array Int)} {Q : Set ℕ} {T : Array Piv} {n : ℕ}
    (h : Elim vs Q T n) :
    finrank ℝ (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q)) ≤ n := by
  classical
  have h1 : Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q) ≤ Submodule.span ℝ
      ((((univ : Finset (Fin 37)).filter fun c : Fin 37 => (T.getD c ⟨0, []⟩).a ≠ 0).image
        fun c : Fin 37 => fnP c (T.getD c ⟨0, []⟩) : Finset (Dual ℝ V37)) : Set (Dual ℝ V37)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    refine (Submodule.span_le.2 ?_ : Sp T ≤ _) (h.up q hq)
    rintro _ ⟨c, rfl⟩
    by_cases hc : (T.getD c ⟨0, []⟩).a = 0
    · show fnP c (T.getD c ⟨0, []⟩) ∈ _
      rw [h.nil c c.isLt hc]; exact zero_mem _
    · exact Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hc⟩)))
  refine (Submodule.finrank_mono h1).trans ((finrank_span_finset_le_card _).trans ?_)
  rw [← h.card]; exact card_image_le

/-- The common zeros of the rows. -/
def Sol (vs : Array (Array Int)) (Q : Set ℕ) : Submodule ℝ V37 where
  carrier := {X | ∀ q ∈ Q, fn (vs.getD q #[]) X = 0}
  add_mem' := fun h h' q hq => by rw [map_add, h q hq, h' q hq, add_zero]
  zero_mem' := fun q _ => map_zero _
  smul_mem' := fun c X h q hq => by rw [map_smul, h q hq, smul_zero]

theorem Elim.sol_le {vs : Array (Array Int)} {Q : Set ℕ} {T : Array Piv} {n : ℕ}
    (h : Elim vs Q T n) : finrank ℝ (Sol vs Q) + n ≤ 37 := by
  classical
  let N := (univ : Finset (Fin 37)).filter fun c : Fin 37 => ¬ (T.getD c ⟨0, []⟩).a ≠ 0
  let g : Sol vs Q →ₗ[ℝ] (N → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : N → Fin 37)).comp (Sol vs Q).subtype
  have hann : ∀ X ∈ Sol vs Q, ∀ f ∈ Sp T, f X = 0 := by
    intro X hX f hf
    have h1 := h.low hf
    clear hf
    induction h1 using Submodule.span_induction with
    | mem x hx => obtain ⟨q, hq, rfl⟩ := hx; exact hX q hq
    | zero => rfl
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨X, hX⟩ h0
    have h1 : ∀ c : Fin 37, (T.getD c ⟨0, []⟩).a = 0 → X c = 0 := fun c hc =>
      congrFun h0 ⟨c, mem_filter.2 ⟨mem_univ _, by simpa using hc⟩⟩
    have h2 : ∀ d : ℕ, ∀ c : Fin 37, 37 ≤ c.val + d → X c = 0 := by
      intro d
      induction d with
      | zero => intro c hc; exact absurd c.isLt (by omega)
      | succ d ih =>
        intro c hc
        by_cases hp : (T.getD c ⟨0, []⟩).a = 0
        · exact h1 c hp
        have h3 := hann X hX _ (mem_sp T c.isLt)
        have h4 : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, c.val < p.1 ∧ p.1 < 37) → fnL l X = 0 := by
          intro l
          induction l with
          | nil => intro _; simp [fnL]
          | cons p l ihl =>
            intro hl
            obtain ⟨g1, g2⟩ := hl p List.mem_cons_self
            obtain ⟨i, q⟩ := p
            rw [fnL_cons g2, LinearMap.add_apply, ihl fun p hp => hl p (List.mem_cons_of_mem _ hp),
              LinearMap.smul_apply, pr_apply, ih ⟨i, g2⟩ (by simp only at g1 ⊢; omega)]
            simp
        rw [fnP, fnL_cons c.isLt, LinearMap.add_apply, h4 _ (h.tri c c.isLt), LinearMap.smul_apply,
          pr_apply, add_zero] at h3
        exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hp)
    exact Subtype.ext (funext fun c => h2 37 c (by omega))
  have h1 := LinearMap.finrank_le_finrank_of_injective hg
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 37)))
    fun c : Fin 37 => (T.getD c ⟨0, []⟩).a ≠ 0
  rw [h.card, card_univ, Fintype.card_fin] at h2
  have : N.card = 37 - n := by show (filter _ _).card = _; omega
  omega

theorem lowRank_spec {vs : Array (Array Int)} (hs : ∀ q, q < vs.size → (vs.getD q #[]).size = 37)
    {m : Mask} {k : ℕ} (hk : 0 < k) (h : lowRank vs m k = true) :
    finrank ℝ (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) ''
      {q | q < vs.size ∧ m.has q = true})) < k := by
  unfold lowRank at h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h1, h2⟩ := elim_spec hs m k vs.size 0 noPivots 0 r (by omega) (Or.inl hk)
    (by convert elim_nil vs using 1; ext q; simp) hr
  exact lt_of_le_of_lt h2.finrank_le (h1.resolve_right hk.ne')

theorem highRank_spec {vs : Array (Array Int)} (hs : ∀ q, q < vs.size → (vs.getD q #[]).size = 37)
    {m : Mask} {k : ℕ} (h : highRank vs m k = true) :
    finrank ℝ (Sol vs {q | q < vs.size ∧ m.has q = true}) + k ≤ 37 := by
  unfold highRank at h
  split at h
  · rename_i T n hr
    obtain ⟨_, h2⟩ := elim_spec hs m 1000 vs.size 0 noPivots 0 (T, n) (by omega) (Or.inl (by norm_num))
      (by convert elim_nil vs using 1; ext q; simp) hr
    have := h2.sol_le
    have hk := of_decide_eq_true h
    simp only at this hk
    omega
  · simp at h

theorem sol_finrank (vs : Array (Array Int)) (Q : Set ℕ) :
    finrank ℝ (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q)) + finrank ℝ (Sol vs Q) = 37 := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q))
  rw [finrank_fin_fun] at h
  have e : (Submodule.span ℝ ((fun q => fn (vs.getD q #[])) '' Q)).dualCoannihilator = Sol vs Q := by
    ext X
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · exact fun h q hq => h _ (Submodule.subset_span ⟨q, hq, rfl⟩)
    · intro hX f hf
      induction hf using Submodule.span_induction with
      | mem x hx => obtain ⟨q, hq, rfl⟩ := hx; exact hX q hq
      | zero => rfl
      | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  rwa [e] at h

end NineSites.Topo
