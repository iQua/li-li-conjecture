import NineSites.Rows

set_option autoImplicit false

/-!
# The covering parity

`parity`: among the deletions of one row from a set of `dim` rows, the number covering a generic
`c` has a parity independent of `c`. Hence `cover_cycle`: the same is true for the members of
any cycle modulo two.
-/
namespace NineSites.Sep
open Finset Module

variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (R : J → V)

omit [Fintype J] in
theorem exists_rep {s : V} (hs : GenS R s) {β : Finset J} (hβ : β.card + 1 = finrank ℝ V)
    (hL : LI R β) (x : V) : ∃ (t : ℝ) (l : J → ℝ), x = t • s + comb R β l := by
  have hlt : sp R β < sp R β ⊔ Submodule.span ℝ {s} := by
    refine lt_of_le_of_ne le_sup_left fun h => hs β (by omega) ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self s)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_sp R hL] at h1
  have htop : sp R β ⊔ Submodule.span ℝ {s} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := x))
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  obtain ⟨l, rfl⟩ := (mem_sp R).1 hy
  exact ⟨t, l, by rw [← h, add_comm]⟩

omit [Fintype J] [FiniteDimensional ℝ V] in
theorem comb_insert_erase {N : Finset J} {j : J} (hj : j ∈ N) (l : J → ℝ) :
    comb R N l = l j • R j + comb R (N.erase j) l := by
  rw [comb_apply, comb_apply, ← add_sum_erase _ _ hj]

omit [Fintype J] [DecidableEq J] [FiniteDimensional ℝ V] in
theorem comb_congr {β : Finset J} {l m : J → ℝ} (h : ∀ j ∈ β, l j = m j) :
    comb R β l = comb R β m := sum_congr rfl fun j hj => by rw [h j hj]

omit [Fintype J] [FiniteDimensional ℝ V] in
/-- With a relation nonzero at `j`, all relations are its multiples. -/
theorem relation_unique {s : V} (hs : GenS R s) {N : Finset J} (hN : N.card = finrank ℝ V)
    {j : J} (hj : j ∈ N) (hL : LI R (N.erase j)) {t u : ℝ} {m k : J → ℝ}
    (hm : t • s + comb R N m = 0) (hmj : m j ≠ 0) (hk : u • s + comb R N k = 0) :
    ∃ x : ℝ, u = x * t ∧ ∀ i ∈ N, k i = x * m i := by
  have hc := card_erase_add_one hj
  set x := k j / m j with hx
  have h1 : (u - x * t) • s + comb R (N.erase j) (k - x • m) = 0 := by
    rw [comb_erase R hj (by simp [hx, div_mul_cancel₀ _ hmj]), map_sub, map_smul]
    have : (u - x * t) • s + (comb R N k - x • comb R N m) =
        (u • s + comb R N k) - x • (t • s + comb R N m) := by module
    rw [this, hm, hk, smul_zero, sub_zero]
  have h2 : u - x * t = 0 := by
    by_contra h
    refine hs (N.erase j) (by omega) ?_
    have h3 : s = (-(u - x * t)⁻¹) • comb R (N.erase j) (k - x • m) := by
      calc s = (u - x * t)⁻¹ • ((u - x * t) • s) := by
            rw [smul_smul, inv_mul_cancel₀ h, one_smul]
        _ = _ := by rw [eq_neg_of_add_eq_zero_left h1, smul_neg, neg_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (comb_mem R _ _)
  rw [h2, zero_smul, zero_add] at h1
  refine ⟨x, by linarith, fun i hi => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [hx, div_mul_cancel₀ _ hmj]
  · have := comb_eq_zero R hL h1 i (mem_erase.2 ⟨hij, hi⟩)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith

open Classical in
theorem parity {s : V} (hs : GenS R s) {x0 : Dual ℝ V} (h0 : ∀ j, 0 < x0 (R j))
    {N : Finset J} (hN : N.card = finrank ℝ V) : ∃ ε : ZMod 2, ∀ c, GenC R s c →
      ∑ j ∈ N, (if Cov R s c (N.erase j) then (1 : ZMod 2) else 0) = ε := by
  by_cases hj : ∃ j ∈ N, LI R (N.erase j)
  swap
  · refine ⟨0, fun c hc => sum_eq_zero fun j hjN => ite_eq_right fun ⟨t, l, _, h⟩ => ?_⟩
    have := card_erase_add_one hjN
    exact hj ⟨j, hjN, LI_of_comb R hc (by omega) h⟩
  obtain ⟨j, hjN, hL⟩ := hj
  have hcard : ∀ i ∈ N, (N.erase i).card + 1 = finrank ℝ V := fun i hi => by
    rw [card_erase_add_one hi, hN]
  -- the relation
  obtain ⟨t, l, hrep⟩ := exists_rep R hs (hcard j hjN) hL (R j)
  let m : J → ℝ := Function.update l j (-1)
  have hmj : m j = -1 := by simp [m]
  have hm : t • s + comb R N m = 0 := by
    have h1 : comb R (N.erase j) m = comb R (N.erase j) l :=
      comb_congr R fun i hi => by simp [m, Function.update_of_ne (ne_of_mem_erase hi)]
    rw [comb_insert_erase R hjN, h1, hmj]
    rw [hrep]
    module
  have hmj' : m j ≠ 0 := by rw [hmj]; norm_num
  have hNne : N.Nonempty := ⟨j, hjN⟩
  -- the count for one `c`
  have key : ∀ c, GenC R s c → ∃ b : J → ℝ, Simple N m b ∧
      (∑ i ∈ N, (if Cov R s c (N.erase i) then (1 : ZMod 2) else 0)) =
        ((ends N m b).card : ZMod 2) := by
    intro c hc
    obtain ⟨t1, b0, hb0⟩ := exists_rep R hs (hcard j hjN) hL c
    let b : J → ℝ := Function.update b0 j 0
    have hb : c = t1 • s + comb R N b := by
      have h1 : comb R (N.erase j) b = comb R (N.erase j) b0 :=
        comb_congr R fun i hi => by simp [b, Function.update_of_ne (ne_of_mem_erase hi)]
      rw [comb_insert_erase R hjN, h1, hb0]
      simp [b]
    have hline : ∀ x : ℝ, c = (t1 + x * t) • s + comb R N (b + x • m) := by
      intro x
      rw [map_add, map_smul]
      have : (t1 + x * t) • s + (comb R N b + x • comb R N m) =
          (t1 • s + comb R N b) + x • (t • s + comb R N m) := by module
      rw [this, hm, smul_zero, add_zero]
      exact hb
    have hval : ∀ x i, (b + x • m) i = m i * x + b i := fun x i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    refine ⟨b, ⟨?_, ?_⟩, ?_⟩
    · intro i hi k hk hik x h1 h2
      have hk' : k ∈ N.erase i := mem_erase.2 ⟨hik.symm, hk⟩
      have h3 := hcard i hi
      have h4 := card_erase_add_one hk'
      refine hc ((N.erase i).erase k) (by omega) (t1 + x * t) (b + x • m) ?_
      rw [comb_erase R hk' (by rw [hval, h2]), comb_erase R hi (by rw [hval, h1])]
      exact hline x
    · intro i hi hmi hbi
      have h1 : c = t1 • s + comb R (N.erase i) b := by rw [comb_erase R hi hbi]; exact hb
      have hLi := LI_of_comb R hc (hcard i hi) h1
      have h2 : t • s + comb R (N.erase i) m = 0 := by rw [comb_erase R hi hmi]; exact hm
      have ht : t = 0 := by
        by_contra ht
        refine hs (N.erase i) (by have := hcard i hi; omega) ?_
        have h3 : s = (-t⁻¹) • comb R (N.erase i) m := by
          calc s = t⁻¹ • (t • s) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = _ := by rw [eq_neg_of_add_eq_zero_left h2, smul_neg, neg_smul]
        rw [h3]
        exact Submodule.smul_mem _ _ (comb_mem R _ _)
      rw [ht, zero_smul, zero_add] at h2
      have hij : j ≠ i := by rintro rfl; exact hmj' hmi
      exact hmj' (comb_eq_zero R hLi h2 j (mem_erase.2 ⟨hij, hjN⟩))
    · rw [ends, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i hi => ?_
      have hiff : Cov R s c (N.erase i) ↔ ∃ x, m i * x + b i = 0 ∧ Feas N m b x := by
        constructor
        · rintro ⟨t2, k, hk, hck⟩
          let k' : J → ℝ := Function.update k i 0
          have hk1 : comb R N k' = comb R (N.erase i) k := by
            rw [comb_insert_erase R hi]
            have h1 : comb R (N.erase i) k' = comb R (N.erase i) k :=
              comb_congr R fun a ha => by simp [k', Function.update_of_ne (ne_of_mem_erase ha)]
            rw [h1]; simp [k']
          have h2 : (t2 - t1) • s + comb R N (k' - b) = 0 := by
            rw [map_sub, hk1]
            have : (t2 - t1) • s + (comb R (N.erase i) k - comb R N b) =
              (t2 • s + comb R (N.erase i) k) - (t1 • s + comb R N b) := by module
            rw [this, ← hck, ← hb, sub_self]
          obtain ⟨x, _, hx⟩ := relation_unique R hs hN hjN hL hm hmj' h2
          have hx' : ∀ a ∈ N, m a * x + b a = k' a := fun a ha => by
            have := hx a ha
            simp only [Pi.sub_apply] at this
            linarith
          refine ⟨x, by rw [hx' i hi]; simp [k'], fun a ha => ?_⟩
          rw [hx' a ha]
          rcases eq_or_ne a i with rfl | hai
          · simp [k']
          · simpa [k', Function.update_of_ne hai] using hk a (mem_erase.2 ⟨hai, ha⟩)
        · rintro ⟨x, h1, h2⟩
          refine ⟨t1 + x * t, b + x • m, fun a ha => ?_, ?_⟩
          · rw [hval]; exact h2 a (mem_of_mem_erase ha)
          · rw [comb_erase R hi (by rw [hval, h1])]; exact hline x
      by_cases h : Cov R s c (N.erase i)
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h), Nat.cast_one]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), Nat.cast_zero]
  by_cases hsign : (∃ i ∈ N, 0 < m i) ∧ ∃ i ∈ N, m i < 0
  · refine ⟨0, fun c hc => ?_⟩
    obtain ⟨b, hb, h⟩ := key c hc
    rw [h, card_ends hb, ite_eq_left hsign.1, ite_eq_left hsign.2]
    split_ifs
    · decide
    · rfl
  · refine ⟨1, fun c hc => ?_⟩
    obtain ⟨b, hb, h⟩ := key c hc
    rw [h, card_ends hb]
    have hne : t ≠ 0 ∨ ∃ i ∈ N, m i ≠ 0 := Or.inr ⟨j, hjN, hmj'⟩
    -- all coefficients have one strict sign
    have hdef : (∀ i ∈ N, 0 < m i) ∨ ∀ i ∈ N, m i < 0 := by
      by_cases hp : ∃ i ∈ N, 0 < m i
      · left
        refine pos_of_nonneg R hs h0 hN hm hne fun i hi => ?_
        by_contra hlt
        exact hsign ⟨hp, i, hi, not_le.1 hlt⟩
      · right
        have h1 : (-t) • s + comb R N (-m) = 0 := by
          rw [map_neg, neg_smul, ← neg_add, hm, neg_zero]
        have h2 := pos_of_nonneg R hs h0 hN h1
          (Or.inr ⟨j, hjN, by simpa using hmj'⟩) fun i hi => by
            simp only [Pi.neg_apply, neg_nonneg]
            by_contra hlt
            exact hp ⟨i, hi, not_le.1 hlt⟩
        exact fun i hi => by simpa using h2 i hi
    rcases hdef with hd | hd
    · have hf : ∃ x, Feas N m b x := by
        refine ⟨∑ i ∈ N, |b i| / m i, fun i hi => ?_⟩
        have h1 : |b i| / m i ≤ ∑ i ∈ N, |b i| / m i :=
          single_le_sum (f := fun i => |b i| / m i)
            (fun k hk => div_nonneg (abs_nonneg _) (hd k hk).le) hi
        have h2 := (div_le_iff₀ (hd i hi)).1 h1
        linarith [neg_abs_le (b i)]
      rw [ite_eq_left hf, ite_eq_left ⟨j, hjN, hd j hjN⟩, ite_eq_right]
      · rfl
      · rintro ⟨i, hi, h⟩; exact lt_asymm h (hd i hi)
    · have hf : ∃ x, Feas N m b x := by
        refine ⟨∑ i ∈ N, |b i| / m i, fun i hi => ?_⟩
        have h1 : ∑ i ∈ N, |b i| / m i ≤ |b i| / m i := by
          have := single_le_sum (f := fun i => -(|b i| / m i))
            (fun k hk => neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
              (hd k hk).le)) hi
          simp only [sum_neg_distrib] at this
          linarith
        have h2 : |b i| / m i * m i = |b i| := div_mul_cancel₀ _ (hd i hi).ne
        nlinarith [neg_abs_le (b i), mul_nonneg_of_nonpos_of_nonpos (hd i hi).le
          (sub_nonpos.2 h1)]
      rw [ite_eq_left hf, ite_eq_right, ite_eq_left ⟨j, hjN, hd j hjN⟩]
      · rfl
      · rintro ⟨i, hi, h⟩; exact lt_asymm h (hd i hi)

open Classical in
/-- **Covering by a cycle.** A cycle supported on sets of `dim - 1` rows covers all generic
vectors with the same parity. -/
theorem cover_cycle {s : V} (hs : GenS R s) {x0 : Dual ℝ V} (h0 : ∀ j, 0 < x0 (R j)) (a : J)
    {f : Chain J} (hf : ∀ β, f β ≠ 0 → β.card + 1 = finrank ℝ V) (hbd : bd f = 0) {c d : V}
    (hc : GenC R s c) (hd : GenC R s d) :
    ∑ β, f β * (if Cov R s c β then 1 else 0) = ∑ β, f β * (if Cov R s d β then 1 else 0) := by
  rw [← bd_cone a hbd, sum_bd, sum_bd]
  refine sum_congr rfl fun N _ => ?_
  by_cases hN : cone a f N = 0
  · rw [hN, zero_mul, zero_mul]
  have ha : a ∈ N := by by_contra h; exact hN (by rw [cone, ite_eq_right h])
  have h1 : f (N.erase a) ≠ 0 := by rwa [cone, ite_eq_left ha] at hN
  have h2 := hf _ h1
  rw [card_erase_add_one ha] at h2
  obtain ⟨ε, hε⟩ := parity R hs h0 h2
  rw [hε c hc, hε d hd]

end NineSites.Sep
