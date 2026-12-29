import PlanarGap.Mix

/-!
# The separation argument

Let `P` be a family of pairs `(u, v)` of edge and session vectors that is closed under addition.
Either some member beats the rate `r` for the capacities `C` and the demands `w`, or a linear
inequality `b v ≤ a u` holds for the whole family and `a C ≤ r b w`.
-/

open Finset

namespace PlanarGap

variable {E J : Type} [Fintype E] [Fintype J]

theorem mem_closure_nnrat (t : ℝ) (ht : 0 ≤ t) :
    t ∈ closure {x : ℝ | ∃ m n : ℕ, 0 < n ∧ x = m / n} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hq : 0 < q := by exact_mod_cast lt_of_le_of_lt ht h1
  refine ⟨q, ⟨q.num.toNat, q.den, q.den_pos, ?_⟩, ?_⟩
  · have h3 : ((q.num.toNat : ℤ) : ℝ) = q.num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    have h4 : ((q.num.toNat : ℕ) : ℝ) = q.num := by exact_mod_cast h3
    rw [h4]
    exact_mod_cast (Rat.num_div_den q).symm
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem separate (P : AddSubmonoid ((E → ℝ) × (J → ℝ))) {C : E → ℝ} {w : J → ℝ} {r : ℝ}
    (hC : ∀ e, 0 < C e) :
    (∃ p ∈ P, ∃ T : ℝ, 0 < T ∧ ∃ r', r < r' ∧ (∀ e, p.1 e ≤ T * C e) ∧
      ∀ j, T * (r' * w j) ≤ p.2 j) ∨
    ∃ (a : E → ℝ) (b : J → ℝ), (∀ e, 0 ≤ a e) ∧ (∀ j, 0 ≤ b j) ∧ (∃ j, b j ≠ 0) ∧
      (∀ p ∈ P, ∑ j, b j * p.2 j ≤ ∑ e, a e * p.1 e) ∧
      ∑ e, a e * C e ≤ r * ∑ j, b j * w j := by
  classical
  -- the rational cone spanned by `P`
  let M : AddSubmonoid ((E → ℝ) × (J → ℝ)) :=
    { carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • x ∈ P}
      zero_mem' := ⟨1, one_pos, by simp⟩
      add_mem' := by
        rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        have h1 := P.nsmul_mem hx m
        have h2 := P.nsmul_mem hy n
        have : ((n * m : ℕ) : ℝ) • (x + y) = m • ((n : ℝ) • x) + n • ((m : ℝ) • y) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
            smul_add]
          push_cast
          rw [mul_comm (m : ℝ)]
        rw [this]
        exact P.add_mem h1 h2 }
  have Mrat : ∀ t ∈ {x : ℝ | ∃ m n : ℕ, 0 < n ∧ x = m / n}, ∀ x ∈ M, t • x ∈ M := by
    rintro t ⟨m, n, hn, rfl⟩ x ⟨k, hk, hx⟩
    refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
    have : ((n * k : ℕ) : ℝ) • ((m / n : ℝ) • x) = m • ((k : ℝ) • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      congr 1
      push_cast
      field_simp
    rw [this]
    exact P.nsmul_mem hx m
  have Ksmul : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure (M : Set ((E → ℝ) × (J → ℝ))),
      t • x ∈ closure (M : Set ((E → ℝ) × (J → ℝ))) := fun t ht x hx =>
    map_mem_closure₂ (f := fun (t : ℝ) (x : (E → ℝ) × (J → ℝ)) => t • x) continuous_smul
      (mem_closure_nnrat t ht) hx Mrat
  have Kadd : ∀ x ∈ closure (M : Set ((E → ℝ) × (J → ℝ))), ∀ y ∈ closure (M : Set _),
      x + y ∈ closure (M : Set ((E → ℝ) × (J → ℝ))) := fun x hx y hy =>
    map_mem_closure₂ (f := fun x y : (E → ℝ) × (J → ℝ) => x + y) continuous_add hx hy
      (fun a ha b hb => M.add_mem ha hb)
  have Kconv : Convex ℝ (closure (M : Set ((E → ℝ) × (J → ℝ)))) := by
    intro x hx y hy a b ha hb _
    exact Kadd _ (Ksmul a ha x hx) _ (Ksmul b hb y hy)
  -- pairs that beat `r`
  let Ω : Set ((E → ℝ) × (J → ℝ)) :=
    {x | ∃ t : ℝ, 0 < t ∧ (∀ e, x.1 e < t * C e) ∧ ∀ j, t * (r * w j) < x.2 j}
  have Ωconv : Convex ℝ Ω := by
    rintro x ⟨t, ht, h1, h2⟩ y ⟨s, hs, h3, h4⟩ a b ha hb hab
    have key : ∀ x1 x2 y1 y2 : ℝ, x1 < x2 → y1 < y2 → a * x1 + b * y1 < a * x2 + b * y2 := by
      intro x1 x2 y1 y2 hx hy
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_lt_mul_of_pos_left hx ha'
        have := mul_le_mul_of_nonneg_left hy.le hb
        linarith
      · have hb1 : b = 1 := by linarith
        rw [← ha', hb1]; linarith
    refine ⟨a * t + b * s, ?_, fun e => ?_, fun j => ?_⟩
    · have := key 0 t 0 s ht hs; simpa using this
    · have := key _ _ _ _ (h1 e) (h3 e)
      show a * x.1 e + b * y.1 e < _
      calc _ < _ := this
        _ = _ := by ring
    · have := key _ _ _ _ (h2 j) (h4 j)
      show _ < a * x.2 j + b * y.2 j
      calc _ = _ := by ring
        _ < _ := this
  have Ωopen : IsOpen Ω := by
    have : Ω = ⋃ t : {t : ℝ // 0 < t}, ({x | ∀ e, x.1 e < t * C e} ∩
        {x : (E → ℝ) × (J → ℝ) | ∀ j, (t : ℝ) * (r * w j) < x.2 j}) := by
      ext x
      simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ht, h1, h2⟩
      · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ht, h1, h2⟩
    rw [this]
    refine isOpen_iUnion fun t => IsOpen.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun e =>
        isOpen_lt ((continuous_apply e).comp continuous_fst) continuous_const
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((continuous_apply j).comp continuous_snd)
  by_cases hdis : Disjoint Ω (closure (M : Set ((E → ℝ) × (J → ℝ))))
  · -- a separating hyperplane
    right
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open Ωconv Ωopen Kconv hdis
    have hu : u ≤ 0 := by
      have := hf2 0 (subset_closure M.zero_mem)
      simpa using this
    have Ωneg : ∀ x ∈ Ω, f x < 0 := fun x hx => lt_of_lt_of_le (hf1 x hx) hu
    set a : E → ℝ := fun e => f (Pi.single e 1, 0) with ha
    set b : J → ℝ := fun j => - f (0, Pi.single j 1) with hb
    have hform : ∀ x : (E → ℝ) × (J → ℝ), f x = ∑ e, a e * x.1 e - ∑ j, b j * x.2 j := by
      intro x
      have h1 : x = ∑ e, x.1 e • ((Pi.single e 1, 0) : (E → ℝ) × (J → ℝ)) +
          ∑ j, x.2 j • ((0, Pi.single j 1) : (E → ℝ) × (J → ℝ)) := by
        refine Prod.ext ?_ ?_
        · funext e
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · funext j
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h1]
      rw [map_add, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, ha, hb]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    -- the point `(C - ε, r w + ε)` and its shifts
    have hpt : ∀ ε : ℝ, 0 < ε → ∀ (s : E → ℝ) (s' : J → ℝ), (∀ e, 0 ≤ s e) → (∀ j, 0 ≤ s' j) →
        ((fun e => C e - ε - s e, fun j => r * w j + ε + s' j) : (E → ℝ) × (J → ℝ)) ∈ Ω := by
      intro ε hε s s' hs hs'
      refine ⟨1, one_pos, fun e => ?_, fun j => ?_⟩
      · have := hs e; dsimp; linarith
      · have := hs' j; dsimp; linarith
    have hval : ∀ ε : ℝ, 0 < ε → ∀ (s : E → ℝ) (s' : J → ℝ), (∀ e, 0 ≤ s e) → (∀ j, 0 ≤ s' j) →
        ∑ e, a e * C e - r * ∑ j, b j * w j - ε * (∑ e, a e + ∑ j, b j) -
          ∑ e, a e * s e - ∑ j, b j * s' j < 0 := by
      intro ε hε s s' hs hs'
      have := Ωneg _ (hpt ε hε s s' hs hs')
      rw [hform] at this
      refine lt_of_eq_of_lt ?_ this
      dsimp only
      rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have e1 : ∑ j, r * (b j * w j) = ∑ j, b j * (r * w j) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ e, ε * a e = ∑ e, a e * ε := Finset.sum_congr rfl fun _ _ => by ring
      have e3 : ∑ j, ε * b j = ∑ j, b j * ε := Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, e2, e3]; ring
    have grow : ∀ c d : ℝ, (∀ s : ℝ, 0 ≤ s → c - d * s < 0) → 0 ≤ d := by
      intro c d h
      by_contra hd
      push Not at hd
      have := h (|c| / (-d)) (div_nonneg (abs_nonneg _) (by linarith))
      have h2 : d * (|c| / (-d)) = -|c| := by
        rw [div_neg, mul_neg, mul_div_cancel₀ _ hd.ne]
      rw [h2] at this
      have := neg_abs_le c
      linarith
    have ha0 : ∀ e, 0 ≤ a e := by
      intro e
      refine grow (∑ e, a e * C e - r * ∑ j, b j * w j - 1 * (∑ e, a e + ∑ j, b j)) (a e) ?_
      intro s hs
      have := hval 1 one_pos (Pi.single e s) 0 (fun e' => by
        by_cases h : e' = e
        · subst h; simpa using hs
        · simp [h]) (fun _ => le_refl _)
      simpa [Pi.single_apply] using this
    have hb0 : ∀ j, 0 ≤ b j := by
      intro j
      refine grow (∑ e, a e * C e - r * ∑ j, b j * w j - 1 * (∑ e, a e + ∑ j, b j)) (b j) ?_
      intro s hs
      have := hval 1 one_pos 0 (Pi.single j s) (fun _ => le_refl _) (fun j' => by
        by_cases h : j' = j
        · subst h; simpa using hs
        · simp [h])
      simpa [Pi.single_apply] using this
    have hmain : ∑ e, a e * C e ≤ r * ∑ j, b j * w j := by
      by_contra h
      push Not at h
      have hs : 0 ≤ ∑ e, a e + ∑ j, b j :=
        add_nonneg (Finset.sum_nonneg fun e _ => ha0 e) (Finset.sum_nonneg fun j _ => hb0 j)
      set s := ∑ e, a e + ∑ j, b j
      set d := ∑ e, a e * C e - r * ∑ j, b j * w j with hd
      have hdpos : 0 < d := by linarith
      have := hval (d / (s + 1)) (by positivity) 0 0 (fun _ => le_refl _) (fun _ => le_refl _)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at this
      have h3 : d / (s + 1) * s ≤ d := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hP : ∀ p ∈ closure (M : Set ((E → ℝ) × (J → ℝ))), 0 ≤ f p := by
      intro p hp
      by_contra h
      push Not at h
      have h1 := hf2 _ (Ksmul ((u - 1) / f p) (div_nonneg_of_nonpos (by linarith) h.le) p hp)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne] at h1
      linarith
    refine ⟨a, b, ha0, hb0, ?_, ?_, hmain⟩
    · by_contra h
      push Not at h
      have h1 : ∑ e, a e * C e ≤ 0 := by simpa [h] using hmain
      have h2 : ∀ e, a e = 0 := by
        intro e
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun e _ => mul_nonneg (ha0 e) (hC e).le)).mp
          (le_antisymm h1 (Finset.sum_nonneg fun e _ => mul_nonneg (ha0 e) (hC e).le)) e (mem_univ e)
        exact (mul_eq_zero.mp this).resolve_right (hC e).ne'
      have := hval 1 one_pos 0 0 (fun _ => le_refl _) (fun _ => le_refl _)
      simp [h, h2] at this
    · intro p hp
      have := hP p (subset_closure ⟨1, one_pos, by simpa using hp⟩)
      rw [hform] at this
      linarith
  · -- a member of `P` that beats `r`
    left
    obtain ⟨x, hx1, hx2⟩ := Set.not_disjoint_iff.mp hdis
    obtain ⟨y, hy1, n, hn, hy2⟩ := mem_closure_iff.mp hx2 Ω Ωopen hx1
    obtain ⟨t, ht, h1, h2⟩ := hy1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : ∀ᶠ r' in nhdsWithin r (Set.Ioi r), ∀ j, t * (r' * w j) < y.2 j := by
      rw [Filter.eventually_all]
      intro j
      have hc : Continuous fun r' : ℝ => t * (r' * w j) := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const (h2 j))
    obtain ⟨r', hr1, hr2⟩ := (this.and self_mem_nhdsWithin).exists
    refine ⟨_, hy2, n * t, mul_pos hn' ht, r', hr2, fun e => ?_, fun j => ?_⟩
    · show (n : ℝ) * y.1 e ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 e).le hn'.le
    · show _ ≤ (n : ℝ) * y.2 j
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hr1 j).le hn'.le

end PlanarGap
