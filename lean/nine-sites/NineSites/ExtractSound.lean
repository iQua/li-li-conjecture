import NineSites.Extract
import NineSites.StepTheorem
import NineSites.MovesSound
import NineSites.Summary

set_option autoImplicit false

/-! # Soundness of the extraction of semimetrics -/
namespace NineSites.Cone
open Finset Module

theorem dim_le_two {J : Type} {F : Submodule ℝ (J → ℝ)} {W : Finset J} {u v : J → ℝ}
    (h : ∀ y ∈ F, ∃ a b : ℝ, ∀ j ∈ W, y j = a * u j + b * v j) : dim F W ≤ 2 := by
  have h1 : F.map (res W) ≤ Submodule.span ℝ (Set.range ![res W u, res W v]) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, b, hab⟩ := h y hy
    have e : res W y = a • (![res W u, res W v] 0) + b • (![res W u, res W v] 1) :=
      funext fun j => hab j.val j.2
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine (Submodule.finrank_mono h1).trans ?_
  have := finrank_range_le_card (R := ℝ) ![res W u, res W v]
  simpa [Set.finrank] using this

end NineSites.Cone

namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-! ### The point of a semimetric -/

/-- The matrix with all entries one. -/
def oneM : Fin 9 → Fin 9 → ℝ := fun _ _ => 1

theorem oneM_mat : Mat 1 oneM := ⟨fun _ _ => rfl, fun _ => rfl⟩

section
variable {D : Fin 9 → Fin 9 → ℝ}

/-- The size at which a semimetric reaches the bound on perimeters. -/
theorem exists_size (hD : Extreme D) (hpos : ∀ x y, x ≠ y → 0 < D x y) :
    ∃ t : ℝ, 0 < t ∧ (∀ i j k, D i j + D i k + D j k ≤ 2 * t) ∧
      ∃ i j k, D i j + D i k + D j k = 2 * t := by
  obtain ⟨⟨i, j, k⟩, -, h⟩ := exists_max_image (univ : Finset (Fin 9 × Fin 9 × Fin 9))
    (fun q => D q.1 q.2.1 + D q.1 q.2.2 + D q.2.1 q.2.2) univ_nonempty
  refine ⟨(D i j + D i k + D j k) / 2, ?_, fun a b c => ?_, i, j, k, by ring⟩
  · have h1 := h (0, 1, 0) (mem_univ _)
    have h2 := hpos 0 1 (by decide)
    have h3 := hpos 1 0 (by decide)
    have h4 := hD.semi.self 0
    simp only at h1
    linarith
  · have := h (a, b, c) (mem_univ _)
    simp only at this
    linarith

/-- The matrix of a semimetric. -/
def matD (t : ℝ) (D : Fin 9 → Fin 9 → ℝ) : Fin 9 → Fin 9 → ℝ := fun i j => t - 2 * D i j

theorem matD_mat (hD : Extreme D) (t : ℝ) : Mat t (matD t D) :=
  ⟨fun i j => by unfold matD; rw [hD.semi.symm i j], fun i => by
    unfold matD; rw [hD.semi.self i]; ring⟩

/-- Values in the three equalities. -/
theorem sameTight_of (hD : Extreme D) (hpos : ∀ x y, x ≠ y → 0 < D x y) {t s : ℝ}
    {h : Fin 9 → Fin 9 → ℝ} (hm : Mat s h)
    (hz : ∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k → rho t (matD t D) i j k false true false = 0 →
      rho s h i j k false true false = 0) : SameTight D fun i j => (s - h i j) / 2 := by
  refine ⟨fun x => by rw [hm.diag]; ring, fun x y => by rw [hm.symm x y], fun x y z e => ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [hm.diag]; ring
  by_cases hyz : y = z
  · subst hyz; rw [hm.diag]; ring
  by_cases hxz : x = z
  · subst hxz
    have h1 := hpos x y hxy
    have h2 := hpos y x hyz
    rw [hD.semi.self] at e
    linarith
  have h1 := hz x y z hxy hxz hyz (by simp only [rho, matD, Mom.sg]; norm_num; linarith)
  simp only [rho, Mom.sg] at h1
  norm_num at h1
  linarith

/-- A positive extreme semimetric gives an extreme ray. -/
theorem ray_of_extreme (hD : Extreme D) (hpos : ∀ x y, x ≠ y → 0 < D x y) {t : ℝ} (ht : 0 < t)
    (hle : ∀ i j k, D i j + D i k + D j k ≤ 2 * t)
    (heq : ∃ i j k, D i j + D i k + D j k = 2 * t) :
    Cone.Ray (En 9) univ (slack t (matD t D)) := by
  refine (ray_iff (by norm_num) (matD_mat hD t)).2 ⟨ht, fun i j k a b c => ?_, fun h s hs hd hz => ?_⟩
  · have h1 := hle i j k
    have h2 := hD.semi.tri i j k
    have h3 := hD.semi.tri i k j
    have h4 := hD.semi.tri j i k
    rw [hD.semi.symm k j] at h3
    rw [hD.semi.symm j i] at h4
    cases a <;> cases b <;> cases c <;> simp only [rho, matD, Mom.sg] <;> norm_num <;> linarith
  · have hm : Mat s h := ⟨hs, hd⟩
    obtain ⟨c, hc⟩ := hD.ray _ (sameTight_of hD hpos (t := t) hm
      fun i j k _ _ _ => hz i j k false true false)
    obtain ⟨i, j, k, e⟩ := heq
    have h1 := hz i j k false false false (by simp only [rho, matD, Mom.sg]; norm_num; linarith)
    simp only [rho, Mom.sg] at h1
    norm_num at h1
    have h2 := hc i j
    have h3 := hc i k
    have h4 := hc j k
    have h5 : s = c * t := by linear_combination h1 / 4 + h2 / 2 + h3 / 2 + h4 / 2 + c / 2 * e
    refine ⟨c, fun x y => ?_⟩
    have h6 := hc x y
    unfold matD
    linear_combination h5 - 2 * h6

/-- Few rows are common to the point and the cut. -/
theorem dim_common (hD : Extreme D) (hpos : ∀ x y, x ≠ y → 0 < D x y) (t : ℝ) :
    Cone.dim (face (En 9) (zset univ (slack t (matD t D)) ∩ zset univ (slack 1 oneM))) univ ≤ 2 := by
  refine dim_le_two (u := slack t (matD t D)) (v := slack 1 oneM) fun y hy => ?_
  obtain ⟨hyE, hy0⟩ := mem_face.1 hy
  obtain ⟨s, h, hm, rfl⟩ := mem_En.1 hyE
  obtain ⟨c, hc⟩ := hD.ray _ (sameTight_of hD hpos (t := t) hm fun i j k h1 h2 h3 h0 => by
    obtain ⟨q, hq⟩ := exists_row h1 h2 h3 false true false
    rw [← hq s h hm.symm]
    refine hy0 q (mem_inter.2 ⟨mem_zero.2 ?_, mem_zero.2 ?_⟩)
    · rw [hq t _ (matD_mat hD t).symm]; exact h0
    · rw [hq 1 _ oneM_mat.symm]; simp [rho, oneM, Mom.sg])
  refine ⟨c, s - c * t, fun q _ => ?_⟩
  have e : h = fun i j => s - 2 * (c * D i j) := by
    funext i j
    have := hc i j
    linarith
  rw [e]
  simp only [slack, rho, matD, oneM]
  ring

end

/-! ### Patterns -/

theorem mem_patterns : ∀ (n : ℕ) (l : List Bool), l.length = n → l ∈ patterns n
  | 0, l, h => by rw [List.length_eq_zero_iff.1 h]; simp [patterns]
  | n + 1, [], h => absurd h (by simp)
  | n + 1, b :: l, h => by
    refine List.mem_flatMap.2 ⟨l, mem_patterns n l (by simpa using h), ?_⟩
    cases b <;> simp

theorem cutSigned_ok (l : List Bool) : (cutSigned l).ok = true := by
  have h : ∀ i, (cutSigned l).at i = (Array.range 9).getD i 0 := fun _ => rfl
  unfold Signed.ok
  simp only [h]
  decide

theorem ones_mat : matOf 9 (Array.replicate 37 1) = oneM := by
  funext i j
  rw [place_eq]
  have h : ∀ i j : Fin 9, place i j < 37 := by decide +kernel
  have := h i j
  simp [Array.getD, this, oneM]

/-- Every cut occurs, with the signs normalized at the first site. -/
theorem exists_cutPoint (τ : Fin 9 → Bool) : ∃ a ∈ cutPoints, a.getD 0 0 = 1 ∧
    ∀ i j, matOf 9 a i j = Mom.sg (τ i) * Mom.sg (τ j) := by
  let l := List.ofFn fun k : Fin 8 => xor (τ 0) (τ k.succ)
  refine ⟨_, List.mem_map.2 ⟨l, mem_patterns 8 l (by simp [l]), rfl⟩, ?_, fun i j => ?_⟩
  · rw [pulled_zero]; rfl
  · rw [pulled_mat _ (cutSigned_ok l), ones_mat]
    have key : ∀ i, (cutSigned l).sgn i = xor (τ 0) (τ i) := by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [Signed.sgn, Signed.sign, cutSigned]
      · have hk : k.val < (List.ofFn fun k : Fin 8 => xor (τ 0) (τ k.succ)).length := by simp
        show ((false :: l).toArray).getD (k.val + 1) false = _
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hk, List.getElem_ofFn]; rfl
    simp only [pull, key, Met.sg_xor, oneM]
    have := Mom.sg_mul_self (τ 0)
    linear_combination (Mom.sg (τ i) * Mom.sg (τ j)) * this

theorem place_cover : ∀ p : Fin 36, ∃ i j : Fin 9, i ≠ j ∧ place i j = p.val + 1 := by
  decide +kernel

/-! ### The theorem -/

/-- **Extraction.** Suppose the list contains all extreme rays up to relabeling, and all patterns
have been checked at all of its points. Then every positive extreme semimetric is a copy of a
certified table. -/
theorem extract {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (hrays : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])))
    (hall : ∀ v, Cone.Ray (En 9) univ v → zset univ v ∈ Orbits data {i | i < data.size})
    (hgood : ∀ i < data.size, ∃ find, pointOk tab n find (data.getD i #[]) = true)
    (hcert : ∀ k < n, tab k ∈ Certified) : Completeness Certified := by
  intro D hD hpos
  obtain ⟨t, ht, hle, heq⟩ := exists_size hD hpos
  have hw := ray_of_extreme hD hpos ht hle heq
  obtain ⟨i, hi, σ, π, hπ, e⟩ := hall _ hw
  obtain ⟨find, hok⟩ := hgood i hi
  set x := data.getD i #[] with hx
  -- the two representatives of the ray are proportional
  have hm' := (matOf_mat 9 x).pull σ π
  obtain ⟨c, hc⟩ := hw.ray (slack (x.getD 0 0 : ℝ) (pull σ π (matOf 9 x))) (slack_mem hm')
    fun q _ h0 => mem_zero.1 (e ▸ mem_zero.2 h0)
  have h0 : slack ((x.getD 0 0 : ℝ) - c * t) (fun i j => pull σ π (matOf 9 x) i j - c * matD t D i j)
      = 0 := by
    funext q
    have := hc q (mem_univ _)
    simp only [slack, rho] at this ⊢
    show _ = (0 : ℝ)
    linear_combination this
  obtain ⟨h1, h2⟩ := slack_inj (by norm_num) ⟨fun i j => by rw [hm'.symm i j, (matD_mat hD t).symm i j],
    fun i => by rw [hm'.diag, (matD_mat hD t).diag]⟩ h0
  have h1 : (x.getD 0 0 : ℝ) = c * t := sub_eq_zero.1 h1
  have h2 : ∀ i j, pull σ π (matOf 9 x) i j = c * matD t D i j := fun i j => sub_eq_zero.1 (h2 i j)
  have hc0 : 0 < c := by
    have h3 := ((ray_iff (by norm_num) (matOf_mat 9 x)).1 (hrays i hi)).1
    rw [h1] at h3
    exact (pos_iff_pos_of_mul_pos h3).2 ht
  -- the signs at the sites of the listed point
  let ε := Equiv.ofBijective π hπ
  have hε : ∀ i, ε.symm (π i) = i := fun i => ε.symm_apply_apply i
  obtain ⟨a, ha, ha0, hat⟩ := exists_cutPoint fun i => σ (ε.symm i)
  have hT : ∀ i j, ((twice x a (place (π i) (π j)) : ℤ) : ℝ) = 2 * c * D i j := by
    intro i j
    have h3 := h2 i j
    unfold twice
    push_cast
    rw [← place_eq, ← place_eq, hat, hε, hε, h1]
    unfold pull matD at h3
    linear_combination -h3
  have hok := List.all_eq_true.1 hok a ha
  unfold switchOk at hok
  rw [Bool.or_eq_true, Bool.or_eq_true] at hok
  rcases hok with (hok | hok) | hok
  · -- a zero entry
    exfalso
    obtain ⟨p, hp, h3⟩ := List.any_eq_true.1 hok
    obtain ⟨i', j', hne, h4⟩ := place_cover ⟨p, List.mem_range.1 hp⟩
    obtain ⟨i', rfl⟩ := hπ.2 i'
    obtain ⟨j', rfl⟩ := hπ.2 j'
    have h5 := hT i' j'
    rw [h4, beq_iff_eq.1 h3] at h5
    have h6 := hpos i' j' fun h => hne (by rw [h])
    have h7 := mul_pos (mul_pos two_pos hc0) h6
    rw [← h5] at h7
    simp at h7
  · -- the common rows
    exfalso
    rw [Bool.and_eq_true, decide_eq_true_iff] at hok
    obtain ⟨h192, hfew⟩ := hok
    obtain ⟨P, ws, h⟩ := exists_tight x (by rwa [rows_length] at h192)
    have hP : (tr x a).toSet ⊆ P := by rw [h.trace]; exact posOf_sub _
    have h3 : 3 ≤ Cone.dim (face (En 9) ((tr x a).toSet.image ws)) univ := by
      unfold fewCommon at hfew
      rw [Bool.or_eq_true, decide_eq_true_iff] at hfew
      rcases hfew with h4 | h4
      · have h5 := h.dim_count hP
        change (tr x a).count < 35 at h4
        omega
      · have h5 := h.dim_ge hP (by norm_num) h4
        omega
    obtain ⟨γ, hγ, hγ'⟩ := relabel σ hπ
    have h4 : zset univ (slack t (matD t D)) ∩ zset univ (slack 1 oneM) =
        img γ (zset univ (vecOf 9 x) ∩ zset univ (vecOf 9 a)) := by
      rw [img_inter, ← zset_univ_tw, ← zset_univ_tw, e]
      unfold vecOf
      rw [hγ' _ _ (matOf_mat 9 x), hγ' _ _ (matOf_mat 9 a)]
      have h5 : pull σ π (matOf 9 a) = oneM := by
        funext i j
        unfold pull oneM
        rw [hat, hε, hε]
        have h6 := Mom.sg_mul_self (σ i)
        have h7 := Mom.sg_mul_self (σ j)
        linear_combination (Mom.sg (σ j) * Mom.sg (σ j)) * h6 + h7
      rw [h5, ha0]; norm_num
    have h5 := dim_common hD hpos t
    rw [h4, dim_face_tw hγ, ← h.image_pos, ← h.trace] at h5
    omega
  · split at hok
    swap
    · simp at hok
    rename_i w _
    rw [Bool.and_eq_true, decide_eq_true_iff] at hok
    obtain ⟨hk, hw'⟩ := hok
    simp only [copyOk, Bool.and_eq_true, decide_eq_true_iff, Checker.all9_iff, beq_iff_eq] at hw'
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hw'
    refine ⟨tab w.k, hcert _ hk, Equiv.ofBijective _ ((Signed.bij h3).comp hπ),
      (w.v : ℝ) / (w.u * (2 * c)), by positivity, fun i j => ?_⟩
    have h7 := h6 (π i) (π j)
    have h8 : (w.u : ℝ) * (2 * c * D i j) =
        w.v * Checker.dist (tab w.k) (w.s.map h3 (π i)) (w.s.map h3 (π j)) := by
      have h9 : Checker.dist (tab w.k) (w.s.map h3 (π i)) (w.s.map h3 (π j)) =
        (((tab w.k).getD (9 * w.s.at (π i) + w.s.at (π j)) 0 : ℕ) : ℝ) := rfl
      rw [← hT, h9]; exact_mod_cast h7
    have h9 : (w.u : ℝ) ≠ 0 := by positivity
    have h10 : (2 * c : ℝ) ≠ 0 := by positivity
    show D i j = _ / _ * Checker.dist (tab w.k) (w.s.map h3 (π i)) (w.s.map h3 (π j))
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h9 h10), ← h8]; ring

end NineSites.Topo
