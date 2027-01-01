import NineSites.Loss.SharpExtension

set_option autoImplicit false

/-!
# Holding the distances of the requested pairs

Let `M` be a symmetric set of pairs. A linear function of the semimetric that depends on the
distances of the pairs in `M` and does not increase with the other distances is positive somewhere
only if it is positive at an extreme semimetric in which every pair at positive distance lies on a
geodesic between the ends of a pair in `M`. In the quotient of such a semimetric by the zero
distances, different maximal pairs come from different pairs in `M`. So the total length of the
maximal pairs is at most the total length of the pairs in `M`.
-/
namespace NineSites
open Finset

section Shorten
variable {V : Type}

/-- The distances after the pair `x y` has been shortened to the length `l`. -/
noncomputable def shorten (e : V → V → ℝ) (x y : V) (l : ℝ) (u v : V) : ℝ :=
  min (e u v) (min (e u x + l + e y v) (e u y + l + e x v))

theorem shorten_semimetric {e : V → V → ℝ} (he : Semimetric e) (x y : V) {l : ℝ} (hl : 0 ≤ l) :
    Semimetric (shorten e x y l) := by
  have n := he.nonneg
  refine ⟨fun u => ?_, fun u v => ?_, fun u v w => ?_⟩
  · unfold shorten
    rw [he.self]
    exact min_eq_left (le_min (by linarith [n u x, n y u]) (by linarith [n u y, n x u]))
  · unfold shorten
    rw [he.symm u v, min_comm (e u x + l + e y v), he.symm u x, he.symm y v, he.symm u y,
      he.symm x v]
    congr 2 <;> ring
  · have c : ∀ a b, shorten e x y l a b = e a b ∨ shorten e x y l a b = e a x + l + e y b ∨
        shorten e x y l a b = e a y + l + e x b := by
      intro a b
      unfold shorten
      rcases min_choice (e a b) (min (e a x + l + e y b) (e a y + l + e x b)) with h | h
      · exact Or.inl h
      · rcases min_choice (e a x + l + e y b) (e a y + l + e x b) with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    have b1 : shorten e x y l u w ≤ e u w := min_le_left _ _
    have b2 : shorten e x y l u w ≤ e u x + l + e y w := (min_le_right _ _).trans (min_le_left _ _)
    have b3 : shorten e x y l u w ≤ e u y + l + e x w := (min_le_right _ _).trans (min_le_right _ _)
    rcases c u v with h1 | h1 | h1 <;> rcases c v w with h2 | h2 | h2 <;> rw [h1, h2]
    · exact b1.trans (he.tri u v w)
    · linarith [he.tri u v x]
    · linarith [he.tri u v y]
    · linarith [he.tri y v w]
    · linarith [n y v, n v x]
    · linarith [n y v, n v y, he.tri u x w]
    · linarith [he.tri x v w]
    · linarith [n x v, n v x, he.tri u y w]
    · linarith [n x v, n v y]

end Shorten

variable {V : Type} [Fintype V]

/-- The largest value of a linear function on the semimetrics of total length one is attained at an
extreme semimetric. -/
theorem exists_extreme_max (φ : (V → V → ℝ) → ℝ) (hφ : IsLinearMap ℝ φ) (hc : Continuous φ)
    (hne : (base V).Nonempty) :
    ∃ e ∈ base V, Extreme e ∧ ∀ d ∈ base V, φ d ≤ φ e := by
  obtain ⟨m, hm, hmax⟩ := base_compact.exists_isMaxOn hne hc.continuousOn
  let F := base V ∩ {e | φ m ≤ φ e}
  have hF : IsCompact F := base_compact.inter_right (isClosed_le continuous_const hc)
  obtain ⟨e, he⟩ := hF.extremePoints_nonempty ⟨m, hm, le_refl (φ m)⟩
  obtain ⟨⟨heb, hem⟩, hext⟩ := mem_extremePoints.1 he
  have hem : φ m ≤ φ e := hem
  refine ⟨e, heb, extreme_of_mem (mem_extremePoints.2 ⟨heb, fun x hx y hy hxy => ?_⟩),
    fun d hd => (hmax hd).trans hem⟩
  have h1 : φ x ≤ φ m := hmax hx
  have h2 : φ y ≤ φ m := hmax hy
  obtain ⟨a, b, ha, hb, hab, h⟩ := id hxy
  have h3 : φ e = a * φ x + b * φ y := by
    rw [← h, hφ.map_add, hφ.map_smul, hφ.map_smul]; rfl
  have h4 : a * φ m + b * φ m = φ m := by rw [← add_mul, hab, one_mul]
  have h5 := mul_le_mul_of_nonneg_left h1 ha.le
  have h6 := mul_le_mul_of_nonneg_left h2 hb.le
  have h7 : φ m ≤ φ x := by
    have : a * φ m ≤ a * φ x := by linarith
    exact le_of_mul_le_mul_left this ha
  have h8 : φ m ≤ φ y := by
    have : b * φ m ≤ b * φ y := by linarith
    exact le_of_mul_le_mul_left this hb
  exact hext x ⟨hx, h7⟩ y ⟨hy, h8⟩ hxy

/-- Scale a nonzero semimetric to total length one. -/
theorem scale_mem {d : V → V → ℝ} (hd : Semimetric d) (hpos : 0 < ∑ x, ∑ y, d x y) :
    (∑ x, ∑ y, d x y)⁻¹ • d ∈ base V := by
  have hi : 0 ≤ (∑ x, ∑ y, d x y)⁻¹ := (inv_pos.2 hpos).le
  refine ⟨⟨fun x => by simp [hd.self], fun x y => by simp [hd.symm x y], fun x y z => ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hd.tri x y z) hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hpos.ne'

/-- **Holding the distances in `M`.** -/
theorem exists_spanned (φ : (V → V → ℝ) → ℝ) (hφ : IsLinearMap ℝ φ) (hc : Continuous φ)
    (M : V → V → Prop) (hM : ∀ u v, M u v → M v u)
    (hmono : ∀ d e : V → V → ℝ, (∀ x y, e x y ≤ d x y) → (∀ u v, M u v → e u v = d u v) → φ d ≤ φ e)
    {d : V → V → ℝ} (hd : Semimetric d) (hpos : 0 < φ d) :
    ∃ e, Extreme e ∧ 0 < φ e ∧
      ∀ x y, 0 < e x y → ∃ u v, M u v ∧ e u v = e u x + e x y + e y v := by
  -- a semimetric with a positive value has a positive total length
  have hsum : ∀ e : V → V → ℝ, Semimetric e → 0 < φ e → 0 < ∑ x, ∑ y, e x y := by
    intro e he h
    refine lt_of_le_of_ne (sum_nonneg fun x _ => sum_nonneg fun y _ => he.nonneg x y) fun h0 => ?_
    have hz : e = 0 := by
      ext x y
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun x _ => sum_nonneg fun y _ => he.nonneg x y)).1 h0.symm x (mem_univ x)
      exact (sum_eq_zero_iff_of_nonneg (fun y _ => he.nonneg x y)).1 h1 y (mem_univ y)
    rw [hz, hφ.map_zero] at h
    exact lt_irrefl _ h
  have hval : ∀ e : V → V → ℝ, φ ((∑ x, ∑ y, e x y)⁻¹ • e) = (∑ x, ∑ y, e x y)⁻¹ * φ e :=
    fun e => by rw [hφ.map_smul]; rfl
  obtain ⟨e, heb, hext, hmax⟩ := exists_extreme_max φ hφ hc ⟨_, scale_mem hd (hsum d hd hpos)⟩
  have he := hext.semi
  have hφe : 0 < φ e := by
    refine lt_of_lt_of_le ?_ (hmax _ (scale_mem hd (hsum d hd hpos)))
    rw [hval]
    exact mul_pos (inv_pos.2 (hsum d hd hpos)) hpos
  refine ⟨e, hext, hφe, fun x y hxy => ?_⟩
  by_contra hn
  push Not at hn
  -- how much `x y` can be shortened
  obtain ⟨ε, hε, hεl, hεM⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ e x y ∧
      ∀ u v, M u v → e u v ≤ e u x + (e x y - ε) + e y v := by
    classical
    haveI : Nonempty (V × V) := ⟨(x, y)⟩
    obtain ⟨q, hq⟩ := Finite.exists_min fun q : V × V =>
      if M q.1 q.2 then e q.1 x + e x y + e y q.2 - e q.1 q.2 else 1
    set f : V × V → ℝ := fun q => if M q.1 q.2 then e q.1 x + e x y + e y q.2 - e q.1 q.2 else 1
    have hf : 0 < f q := by
      simp only [f]
      split_ifs with h
      · have h1 := he.tri q.1 x q.2
        have h2 := he.tri x y q.2
        exact lt_of_le_of_ne (by linarith) fun h3 => hn _ _ h (by linarith)
      · exact one_pos
    refine ⟨min (f q) (e x y), lt_min hf hxy, min_le_right _ _, fun u v h => ?_⟩
    have h1 : f q ≤ f (u, v) := hq (u, v)
    have h2 : f (u, v) = e u x + e x y + e y v - e u v := if_pos h
    linarith [min_le_left (f q) (e x y)]
  set e' := shorten e x y (e x y - ε) with he'
  have hs := shorten_semimetric he x y (l := e x y - ε) (by linarith)
  have hle : ∀ u v, e' u v ≤ e u v := fun u v => min_le_left _ _
  have heq : ∀ u v, M u v → e' u v = e u v := by
    intro u v h
    refine min_eq_left (le_min (hεM u v h) ?_)
    have := hεM v u (hM u v h)
    rw [he.symm u v, he.symm u y, he.symm x v]
    linarith
  have hlt : e' x y < e x y := by
    have h1 : e' x y ≤ e x x + (e x y - ε) + e y y := (min_le_right _ _).trans (min_le_left _ _)
    rw [he.self, he.self] at h1
    linarith
  have hφ' : φ e ≤ φ e' := hmono e e' hle heq
  have hpos' : 0 < φ e' := hφe.trans_le hφ'
  have hs0 := hsum e' hs hpos'
  have hs1 : ∑ u, ∑ v, e' u v < 1 := by
    rw [← heb.2]
    exact sum_lt_sum (fun u _ => sum_le_sum fun v _ => hle u v)
      ⟨x, mem_univ x, sum_lt_sum (fun v _ => hle x v) ⟨y, mem_univ y, hlt⟩⟩
  have h1 := hmax _ (scale_mem hs hs0)
  rw [hval] at h1
  have h2 : 1 < (∑ u, ∑ v, e' u v)⁻¹ := (one_lt_inv₀ hs0).2 hs1
  have h3 := mul_lt_mul_of_pos_right h2 hpos'
  linarith

open Classical in
/-- In the quotient by the zero distances the maximal pairs come from different pairs in `M`. -/
theorem total_le {W : Type} [Fintype W] {d : W → W → ℝ} (hd : Semimetric d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (π : V → W) (hπ : Function.Surjective π) (M : V → V → Prop)
    (hspan : ∀ x y, 0 < d (π x) (π y) → ∃ u v, M u v ∧
      d (π u) (π v) = d (π u) (π x) + d (π x) (π y) + d (π y) (π v)) :
    total d ≤ ∑ u, ∑ v, if M u v then d (π u) (π v) else 0 := by
  have h1 : ∑ u, ∑ v, (if M u v then d (π u) (π v) else 0) =
      ∑ a, ∑ b, ∑ q : V × V with (π q.1, π q.2) = (a, b), if M q.1 q.2 then d a b else 0 := by
    rw [← Fintype.sum_prod_type' fun u v => if M u v then d (π u) (π v) else 0,
      ← Fintype.sum_prod_type' fun a b => ∑ q : V × V with (π q.1, π q.2) = (a, b),
        if M q.1 q.2 then d a b else 0,
      ← sum_fiberwise univ (fun q : V × V => (π q.1, π q.2))]
    refine sum_congr rfl fun a _ => sum_congr rfl fun q hq => ?_
    have := Prod.mk.inj (mem_filter.1 hq).2
    rw [this.1, this.2]
  have h2 : total d = ∑ a, ∑ b, if Maximal' d a b then d a b else 0 := by
    unfold total; congr!
  rw [h1, h2]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have hnn : ∀ q ∈ univ.filter fun q : V × V => (π q.1, π q.2) = (a, b),
      0 ≤ if M q.1 q.2 then d a b else 0 := fun q _ => by
    split_ifs; exacts [hd.nonneg a b, le_rfl]
  split_ifs with hm
  swap
  · exact sum_nonneg hnn
  obtain ⟨x, rfl⟩ := hπ a
  obtain ⟨y, rfl⟩ := hπ b
  obtain ⟨u, v, hM, he⟩ := hspan x y (hpos _ _ hm.1)
  have h0 := hpos _ _ hm.1
  have hu : π u = π x := by
    by_contra hne
    have t := hd.tri (π u) (π y) (π v)
    by_cases h : π u = π y
    · rw [h] at he
      linarith [hd.nonneg (π y) (π x)]
    · have := (hm.2 _ hne h).2
      rw [hd.symm (π y), hd.symm (π x) (π u)] at this
      linarith
  have hv : π v = π y := by
    by_contra hne
    have t := hd.tri (π u) (π x) (π v)
    by_cases h : π v = π x
    · rw [h] at he
      linarith [hd.nonneg (π y) (π x)]
    · have := (hm.2 _ h hne).1
      linarith
  have := single_le_sum hnn (mem_filter.2 ⟨mem_univ (u, v), by rw [hu, hv]⟩)
  rwa [if_pos hM] at this

open Classical in
/-- **The price inequality with the constant two.** Keep only the messages between the pairs in `M`.
Every kept pair loses at most the loss in each direction. -/
theorem price_held (hcomplete : Completeness Checker.Charged) (hV : Fintype.card V ≤ 9)
    {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy V I τ) (M : V → V → Prop)
    (hM : ∀ u v, M u v → M v u) {d : V → V → ℝ} (hd : Semimetric d) :
    ∑ i, (if M (P.src i) (P.dst i) then d (P.src i) (P.dst i) * P.rate i else 0) ≤
      ∑ t, d (P.tail t) (P.head t) * P.cost t +
        P.loss * ∑ u, ∑ v, if M u v then d u v else 0 := by
  let φ : (V → V → ℝ) → ℝ := fun e =>
    ∑ i, (if M (P.src i) (P.dst i) then e (P.src i) (P.dst i) * P.rate i else 0) -
      (∑ t, e (P.tail t) (P.head t) * P.cost t + P.loss * ∑ u, ∑ v, if M u v then e u v else 0)
  have hφ : IsLinearMap ℝ φ := by
    have a1 : ∀ (p : Prop) [Decidable p] (a b : ℝ), (if p then a + b else 0) =
        (if p then a else 0) + (if p then b else 0) := fun p _ a b => by split_ifs <;> simp
    have a2 : ∀ (p : Prop) [Decidable p] (c a : ℝ), (if p then c * a else 0) =
        c * (if p then a else 0) := fun p _ c a => by split_ifs <;> simp
    constructor
    · intro x y
      simp only [φ, Pi.add_apply, add_mul, a1, sum_add_distrib]
      ring
    · intro c x
      simp only [φ, Pi.smul_apply, smul_eq_mul, mul_assoc, a2, ← mul_sum]
      ring
  have hc : Continuous φ := by
    refine Continuous.sub (continuous_finset_sum _ fun i _ => ?_)
      ((continuous_finset_sum _ fun t _ => by fun_prop).add (continuous_const.mul
        (continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => ?_)))
    · split_ifs
      · fun_prop
      · exact continuous_const
    · split_ifs
      · fun_prop
      · exact continuous_const
  suffices h : φ d ≤ 0 from sub_nonpos.1 h
  by_contra hn
  push Not at hn
  obtain ⟨e, he, hpos, hspan⟩ := exists_spanned φ hφ hc M hM (fun d e hle heq => by
    have e1 : ∀ i, (if M (P.src i) (P.dst i) then e (P.src i) (P.dst i) * P.rate i else 0) =
        if M (P.src i) (P.dst i) then d (P.src i) (P.dst i) * P.rate i else 0 := fun i => by
      split_ifs with h; exacts [by rw [heq _ _ h], rfl]
    have e2 : ∀ u v, (if M u v then e u v else 0) = if M u v then d u v else 0 := fun u v => by
      split_ifs with h; exacts [heq _ _ h, rfl]
    have e3 : ∑ t, e (P.tail t) (P.head t) * P.cost t ≤ ∑ t, d (P.tail t) (P.head t) * P.cost t :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hle _ _) (P.cost_nonneg t)
    simp only [φ, e1, e2]
    linarith) hd hn
  refine absurd hpos (not_lt.2 (sub_nonpos.2 ?_))
  -- merge the sites at distance zero
  obtain ⟨W, π, d', hπ, hd', hpos', hdd⟩ := exists_quotient he
  haveI : Fintype W := Fintype.ofSurjective π hπ
  have hW : Fintype.card W ≤ 9 := (Fintype.card_le_of_surjective π hπ).trans hV
  have htot : total d' ≤ ∑ u, ∑ v, if M u v then e u v else 0 := by
    simp only [hdd]
    refine total_le hd'.semi hpos' π hπ M fun x y h => ?_
    obtain ⟨u, v, h1, h2⟩ := hspan x y (by rwa [hdd])
    exact ⟨u, v, h1, by simpa only [hdd] using h2⟩
  -- fix the other messages
  let J : I → Prop := fun i => M (P.src i) (P.dst i)
  obtain ⟨Ω', hne, hfix, hloss⟩ := P.exists_fix J
  have h1 := priceLoss_total hcomplete hW hd' hpos' _ τ ((P.fix J Ω' hne hfix).map π)
  unfold Noisy.PriceIneq at h1
  change ∑ i : {i // J i}, d' (π (P.src i.1)) (π (P.dst i.1)) * P.rate i.1 ≤
    ∑ t, d' (π (P.tail t)) (π (P.head t)) * P.cost t + total d' * (P.fix J Ω' hne hfix).loss at h1
  have h2 : ∑ i, (if J i then e (P.src i) (P.dst i) * P.rate i else 0) =
      ∑ i : {i // J i}, d' (π (P.src i.1)) (π (P.dst i.1)) * P.rate i.1 := by
    rw [← sum_filter]
    simp only [hdd]
    exact sum_subtype _ (fun i => by simp) (fun i => d' (π (P.src i)) (π (P.dst i)) * P.rate i)
  have h3 : 0 ≤ total d' := by
    unfold total
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => by
      split_ifs; exacts [hd'.semi.nonneg a b, le_rfl]
  have h4 := mul_le_mul_of_nonneg_left hloss h3
  have h5 := mul_le_mul_of_nonneg_right htot P.loss_nonneg
  have h6 : ∑ t, e (P.tail t) (P.head t) * P.cost t =
      ∑ t, d' (π (P.tail t)) (π (P.head t)) * P.cost t := by simp only [hdd]
  change ∑ i, (if J i then e (P.src i) (P.dst i) * P.rate i else 0) ≤ _
  rw [h2, h6, mul_comm P.loss]
  linarith

end NineSites
