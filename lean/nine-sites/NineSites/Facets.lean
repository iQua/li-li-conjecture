import NineSites.Rays

set_option autoImplicit false

/-!
# Counting selected sets along a corank-two set

`τ` has two rows fewer than the dimension. Along an edge from `v` to `u` the number of selected
sets at `v` containing `τ` has the same parity as at `u`. When `τ` is tight at no other ray,
that number is even.
-/
namespace NineSites.Sep
open Finset Module

variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] {R : J → V}

theorem LI_insert {S : Finset J} {j : J} (hS : LI R S) {y : Dual ℝ V}
    (hy : ∀ i ∈ S, y (R i) = 0) (hj : y (R j) ≠ 0) : LI R (insert j S) := by
  rw [LI, coe_insert]
  refine LinearIndepOn.insert hS fun h => hj ?_
  have : y ∈ (sp R S).dualAnnihilator := (mem_ann R).2 hy
  exact (Submodule.mem_dualAnnihilator y).1 this _ h

open Classical in
/-- The number of selected sets, as a count of endpoints. -/
theorem count_dir {b : J → ℝ} (hb : GenB R b) {v : Dual ℝ V} (hv : IsRay R v) {τ : Finset J}
    (hτ : τ ⊆ zs R v) (hc : τ.card + 2 = finrank ℝ V) (hL : LI R τ) {y0 : Dual ℝ V}
    (hy0 : ∀ j ∈ τ, y0 (R j) = b j) {d : Dual ℝ V} (hd : ∀ j ∈ τ, d (R j) = 0)
    (hdv : ∀ a : ℝ, d ≠ a • v) :
    Simple (zs R v \ τ) (fun j => d (R j)) (fun j => y0 (R j) - b j) ∧
    ∑ j ∈ τᶜ, (if Sel R b (zs R v) (insert j τ) then (1 : ZMod 2) else 0) =
      ((ends (zs R v \ τ) (fun j => d (R j)) (fun j => y0 (R j) - b j)).card : ZMod 2) := by
  have hval : ∀ (x : ℝ) j, (y0 + x • d) (R j) = b j + (d (R j) * x + (y0 (R j) - b j)) :=
    fun x j => by simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hvalτ : ∀ (x : ℝ), ∀ j ∈ τ, (y0 + x • d) (R j) = b j := fun x j hj => by
    rw [hval, hd j hj, hy0 j hj]; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj hij x h1 h2
    obtain ⟨hiv, hiτ⟩ := mem_sdiff.1 hi
    obtain ⟨hjv, hjτ⟩ := mem_sdiff.1 hj
    have h3 : LI R (insert i (insert j τ)) := hb _ ⟨y0 + x • d, fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      · rw [hval, h1, add_zero]
      rcases mem_insert.1 hk with rfl | hk
      · rw [hval, h2, add_zero]
      · exact hvalτ x k hk⟩
    have h4 := card_add_one_le hv.ne (insert_subset hiv (insert_subset hjv hτ)) h3
    rw [card_insert_of_notMem (by simp [hij, hiτ]), card_insert_of_notMem hjτ] at h4
    omega
  · intro i hi hdi hbi
    obtain ⟨hiv, hiτ⟩ := mem_sdiff.1 hi
    have h3 : LI R (insert i τ) := hb _ ⟨y0, fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      · linarith
      · exact hy0 k hk⟩
    obtain ⟨a, ha⟩ := ann_line hv.ne (insert_subset hiv hτ) h3
      (by rw [card_insert_of_notMem hiτ]; omega) (y := d) (fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · exact hdi
        · exact hd j hj)
    exact hdv a ha
  · have hsub : zs R v \ τ ⊆ τᶜ := fun j hj => mem_compl.2 (mem_sdiff.1 hj).2
    rw [ends, card_filter, Nat.cast_sum, ← sum_subset hsub]
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨hjv, hjτ⟩ := mem_sdiff.1 hj
      have hiff : Sel R b (zs R v) (insert j τ) ↔ ∃ x, d (R j) * x + (y0 (R j) - b j) = 0 ∧
          Feas (zs R v \ τ) (fun j => d (R j)) (fun j => y0 (R j) - b j) x := by
        constructor
        · rintro ⟨-, -, y, hy, hyZ⟩
          obtain ⟨x, z, hxz⟩ := ann_plane hv.ne hτ hL hc hd hdv (y := y - y0) (fun k hk => by
            rw [LinearMap.sub_apply, hy k (mem_insert_of_mem hk), hy0 k hk, sub_self])
          have h1 : ∀ k ∈ zs R v, y (R k) = b k + (d (R k) * x + (y0 (R k) - b k)) := by
            intro k hk
            have h2 := congrArg (fun f : Dual ℝ V => f (R k)) hxz
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, (mem_zs R).1 hk, mul_zero, add_zero] at h2
            linarith
          refine ⟨x, ?_, fun k hk => ?_⟩
          · have := h1 j hjv
            rw [hy j (mem_insert_self _ _)] at this
            linarith
          · have := h1 k (mem_sdiff.1 hk).1
            have h2 := hyZ k (mem_sdiff.1 hk).1
            simp only
            linarith
        · rintro ⟨x, h1, h2⟩
          refine ⟨insert_subset hjv hτ, by rw [card_insert_of_notMem hjτ]; omega, y0 + x • d,
            fun k hk => ?_, fun k hk => ?_⟩
          · rcases mem_insert.1 hk with rfl | hk
            · rw [hval, h1, add_zero]
            · exact hvalτ x k hk
          · by_cases hkτ : k ∈ τ
            · exact (hvalτ x k hkτ).ge
            · rw [hval]
              have := h2 k (mem_sdiff.2 ⟨hk, hkτ⟩)
              simp only at this
              linarith
      by_cases h : Sel R b (zs R v) (insert j τ)
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h), Nat.cast_one]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), Nat.cast_zero]
    · intro j hj hjn
      refine ite_eq_right fun h => hjn (mem_sdiff.2 ⟨h.1 (mem_insert_self _ _), mem_compl.1 hj⟩)

open Classical in
/-- **Along an edge.** The parity depends only on the rows common to both ends. -/
theorem count_edge {b : J → ℝ} (hb : GenB R b) {v u : Dual ℝ V} (hv : IsRay R v)
    (hu : IsRay R u) (hne : zs R u ≠ zs R v) {τ : Finset J} (hτ : τ ⊆ zs R v)
    (hτu : τ ⊆ zs R u) (hc : τ.card + 2 = finrank ℝ V) (hL : LI R τ) {y0 : Dual ℝ V}
    (hy0 : ∀ j ∈ τ, y0 (R j) = b j) :
    ∑ j ∈ τᶜ, (if Sel R b (zs R v) (insert j τ) then (1 : ZMod 2) else 0) =
      if ∀ j ∈ zs R v ∩ zs R u, b j ≤ y0 (R j) then 1 else 0 := by
  have huv : ∀ a : ℝ, u ≠ a • v := fun a h => hne (zs_smul hu.ne h)
  obtain ⟨hs, h⟩ := count_dir hb hv hτ hc hL hy0 (d := u) (fun j hj => (mem_zs R).1 (hτu hj)) huv
  rw [h, card_ends hs]
  have hpos : ∃ j ∈ zs R v \ τ, 0 < u (R j) := by
    by_contra h
    push Not at h
    refine hne (hv.eq_of_subset hu fun j hj => (mem_zs R).2 ?_)
    by_cases hjτ : j ∈ τ
    · exact (mem_zs R).1 (hτu hjτ)
    · exact le_antisymm (h j (mem_sdiff.2 ⟨hj, hjτ⟩)) (hu.nonneg j)
  have hneg : ¬ ∃ j ∈ zs R v \ τ, u (R j) < 0 := fun ⟨j, _, h⟩ => absurd h (not_lt.2 (hu.nonneg j))
  have hiff : (∃ x, Feas (zs R v \ τ) (fun j => u (R j)) (fun j => y0 (R j) - b j) x) ↔
      ∀ j ∈ zs R v ∩ zs R u, b j ≤ y0 (R j) := by
    constructor
    · rintro ⟨x, hx⟩ j hj
      obtain ⟨h1, h2⟩ := mem_inter.1 hj
      by_cases hjτ : j ∈ τ
      · exact (hy0 j hjτ).ge
      · have := hx j (mem_sdiff.2 ⟨h1, hjτ⟩)
        simp only [(mem_zs R).1 h2, zero_mul, zero_add] at this
        linarith
    · intro h
      refine ⟨∑ i, |y0 (R i) - b i| / u (R i), fun j hj => ?_⟩
      obtain ⟨h1, -⟩ := mem_sdiff.1 hj
      simp only
      rcases (hu.nonneg j).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul, zero_add]
        linarith [h j (mem_inter.2 ⟨h1, (mem_zs R).2 h2.symm⟩)]
      · have h3 : |y0 (R j) - b j| / u (R j) ≤ ∑ i, |y0 (R i) - b i| / u (R i) :=
          single_le_sum (f := fun i => |y0 (R i) - b i| / u (R i))
            (fun i _ => div_nonneg (abs_nonneg _) (hu.nonneg i)) (mem_univ j)
        have h4 := (div_le_iff₀ h2).1 h3
        linarith [neg_abs_le (y0 (R j) - b j)]
  rw [ite_eq_left hpos, ite_eq_right hneg]
  by_cases hf : ∀ j ∈ zs R v ∩ zs R u, b j ≤ y0 (R j)
  · rw [ite_eq_left hf, ite_eq_left (hiff.2 hf)]; norm_num
  · rw [ite_eq_right hf, ite_eq_right (fun h => hf (hiff.1 h))]; norm_num

open Classical in
/-- **At a single ray.** -/
theorem count_alone {b : J → ℝ} (hb : GenB R b) {v : Dual ℝ V} (hv : IsRay R v)
    (hR : Submodule.span ℝ (Set.range R) = ⊤) {τ : Finset J} (hτ : τ ⊆ zs R v)
    (hc : τ.card + 2 = finrank ℝ V) (hL : LI R τ) {y0 : Dual ℝ V}
    (hy0 : ∀ j ∈ τ, y0 (R j) = b j)
    (halone : ∀ u, IsRay R u → τ ⊆ zs R u → zs R u = zs R v) :
    ∑ j ∈ τᶜ, (if Sel R b (zs R v) (insert j τ) then (1 : ZMod 2) else 0) = 0 := by
  -- a direction that is nonnegative on the tight rows leads to another ray
  have hno : ∀ d : Dual ℝ V, (∀ j ∈ τ, d (R j) = 0) → (∀ a : ℝ, d ≠ a • v) →
      ∃ j ∈ zs R v \ τ, d (R j) < 0 := by
    intro d hd hdv
    by_contra h
    push Not at h
    have hdn : ∀ j ∈ zs R v, 0 ≤ d (R j) := fun j hj => by
      by_cases hjτ : j ∈ τ
      · exact (hd j hjτ).ge
      · exact h j (mem_sdiff.2 ⟨hj, hjτ⟩)
    have hout : (univ.filter fun j => v (R j) ≠ 0).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      refine hv.ne (LinearMap.ext_on_range hR fun j => ?_)
      simpa using h (mem_univ j)
    obtain ⟨k, hk, hmin⟩ := exists_min_image _ (fun j => d (R j) / v (R j)) hout
    have hkv : 0 < v (R k) := lt_of_le_of_ne (hv.nonneg k) (Ne.symm (mem_filter.1 hk).2)
    set t := d (R k) / v (R k) with ht
    have htk : t * v (R k) = d (R k) := div_mul_cancel₀ _ hkv.ne'
    let u : Dual ℝ V := d - t • v
    have huval : ∀ j, u (R j) = d (R j) - t * v (R j) := fun j => by simp [u]
    have hun : u ≠ 0 := fun h => hdv t (sub_eq_zero.1 h)
    have huτ : ∀ j ∈ τ, u (R j) = 0 := fun j hj => by
      rw [huval, hd j hj, (mem_zs R).1 (hτ hj)]; ring
    have huk : u (R k) = 0 := by rw [huval, htk, sub_self]
    have hins : insert k τ ⊆ zs R u := insert_subset ((mem_zs R).2 huk)
      fun j hj => (mem_zs R).2 (huτ j hj)
    have hkτ : k ∉ τ := fun h => hkv.ne' ((mem_zs R).1 (hτ h))
    have hray : IsRay R u := by
      refine ⟨hun, fun j => ?_, fun y hy => ?_⟩
      · rw [huval]
        rcases (hv.nonneg j).eq_or_lt with h1 | h1
        · rw [← h1, mul_zero, sub_zero]; exact hdn j ((mem_zs R).2 h1.symm)
        · have h2 := hmin j (mem_filter.2 ⟨mem_univ _, h1.ne'⟩)
          have h3 := (le_div_iff₀ h1).1 h2
          linarith
      · exact ann_line hun hins
          (LI_insert hL (fun i hi => (mem_zs R).1 (hτ hi)) hkv.ne')
          (by rw [card_insert_of_notMem hkτ]; omega)
          fun j hj => hy j ((mem_zs R).1 (hins hj))
    have h1 := halone u hray fun j hj => (mem_zs R).2 (huτ j hj)
    have h2 : k ∈ zs R v := h1 ▸ (mem_zs R).2 huk
    exact hkv.ne' ((mem_zs R).1 h2)
  obtain ⟨d, hd, hdv⟩ := exists_dir (v := v) hL hc.le
  obtain ⟨hs, h⟩ := count_dir hb hv hτ hc hL hy0 hd hdv
  obtain ⟨i, hi, hi2⟩ := hno d hd hdv
  obtain ⟨j, hj, hj2⟩ := hno (-d) (fun j hj => by simp [hd j hj]) fun a ha =>
    hdv (-a) (LinearMap.ext fun x => by
      have := LinearMap.congr_fun ha x
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢
      linarith)
  have hp : ∃ j ∈ zs R v \ τ, 0 < d (R j) := ⟨j, hj, by simpa using hj2⟩
  have hn : ∃ j ∈ zs R v \ τ, d (R j) < 0 := ⟨i, hi, hi2⟩
  rw [h, card_ends hs, ite_eq_left hp, ite_eq_left hn]
  split_ifs
  · decide
  · rfl

end NineSites.Sep
