import NineSites.Summary
import NineSites.Loss.General
import NineSites.Loss.Restrict

set_option autoImplicit false

/-!
# One constant for all prices

`PriceLoss d K` has an error that depends on the price. The rates below a multiple of the loss are
dropped and the others are lowered. Then there is no error, and one multiple works for all
semimetrics on at most nine sites.
-/
namespace NineSites
open Finset

theorem PriceLoss.mono {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} {K K' : ℝ}
    (h : PriceLoss d K) (hK : K ≤ K') : PriceLoss d K' := by
  intro I τ _ _ _ P
  have := h I τ P
  unfold Noisy.PriceIneq at this ⊢
  linarith [mul_le_mul_of_nonneg_right hK P.loss_nonneg]

theorem PriceLoss.smul {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} {K : ℝ}
    (h : PriceLoss d K) {c : ℝ} (hc : 0 ≤ c) : PriceLoss (fun x y => c * d x y) (c * K) := by
  intro I τ _ _ _ P
  have := mul_le_mul_of_nonneg_left (h I τ P) hc
  unfold Noisy.PriceIneq
  simpa only [mul_add, mul_sum, mul_assoc] using this

/-- Two sites: the cut separating them. -/
theorem priceLoss_two {V : Type} [Fintype V] [DecidableEq V] (hc : Fintype.card V = 2)
    {d : V → V → ℝ} (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y) :
    ∃ K, PriceLoss d K := by
  obtain ⟨u, v, huv, huniv⟩ := card_eq_two.1 (by rwa [card_univ] : (univ : Finset V).card = 2)
  have hcase : ∀ x, x = u ∨ x = v := fun x => by
    have := mem_univ x
    rw [huniv] at this
    simpa using this
  have hsep : ∀ x y, x ≠ y → sep ({u} : Finset V) x y ∧ d x y = d u v := by
    intro x y hne
    rcases hcase x with rfl | rfl <;> rcases hcase y with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨by simp [sep, huv.symm], rfl⟩
    · exact ⟨by simp [sep, huv.symm], hd.symm _ _⟩
    · exact absurd rfl hne
  refine ⟨_, priceLoss_of_signed (κ := Unit) hd hpos (fun _ => {u}) (fun _ => d u v) 1 one_pos ?_ ?_⟩
  · intro s t h
    simp [(hsep s t h.1).1, (hsep s t h.1).2]
  · intro x y h B f hB hf _
    obtain ⟨h1, h2⟩ := hsep x y h.1
    have hx : x ∈ side ({u} : Finset V) x := by unfold side; split_ifs with hx <;> simp_all
    have hy : y ∉ side ({u} : Finset V) x := by
      unfold side
      unfold sep at h1
      split_ifs with hx
      · tauto
      · simp only [mem_compl]; tauto
    have a1 := hf (side {u} x, true) hx hy
    have a2 := hf (side {u} x, false) hx hy
    simp only [univ_unique, sum_const, card_singleton, one_smul, ite_eq_left h1, h2, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [a1.2, a2.1]) (hpos u v huv).le

/-- The rates after a loss: `r - C * loss`, or zero if this is negative. -/
noncomputable def Noisy.left {V I τ : Type} [Fintype I] [LinearOrder τ] (P : Noisy V I τ)
    (C : ℝ) (i : I) : ℝ := max (P.rate i - C * P.loss) 0

/-- The price inequality for the lowered rates. -/
def SoftPrice {V : Type} (d : V → V → ℝ) (C : ℝ) : Prop :=
  ∀ (I τ : Type) [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy V I τ),
    ∑ i, d (P.src i) (P.dst i) * P.left C i ≤ ∑ t, d (P.tail t) (P.head t) * P.cost t

theorem SoftPrice.mono {V : Type} {d : V → V → ℝ} (hd : Semimetric d) {C C' : ℝ}
    (h : SoftPrice d C) (hC : C ≤ C') : SoftPrice d C' := by
  intro I τ _ _ _ P
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hd.nonneg _ _)) (h I τ P)
  exact max_le_max (by linarith [mul_le_mul_of_nonneg_right hC P.loss_nonneg]) le_rfl

/-- A positive price with an error gives the inequality for the lowered rates, also after merging
sites. -/
theorem softPrice_of_loss {V W : Type} [Fintype W] [DecidableEq W] {d' : W → W → ℝ}
    (hd : Semimetric d') (hpos : ∀ x y, x ≠ y → 0 < d' x y) {K : ℝ} (hK : PriceLoss d' K)
    (π : V → W) : ∃ C, 0 ≤ C ∧ SoftPrice (fun x y => d' (π x) (π y)) C := by
  -- the least positive distance
  obtain ⟨m, hm, hmd⟩ : ∃ m, 0 < m ∧ ∀ x y, x ≠ y → m ≤ d' x y := by
    by_cases hne : ((univ : Finset (W × W)).filter fun q => q.1 ≠ q.2).Nonempty
    · obtain ⟨q, hq, hmin⟩ := exists_min_image _ (fun q : W × W => d' q.1 q.2) hne
      exact ⟨_, hpos _ _ (mem_filter.1 hq).2, fun x y h => hmin (x, y) (by simpa using h)⟩
    · refine ⟨1, one_pos, fun x y h => absurd ⟨(x, y), by simpa using h⟩ hne⟩
  have hK0 := hK.mono (le_max_left K 0)
  set L := max K 0
  have hL : 0 ≤ L := le_max_right _ _
  refine ⟨L / m, by positivity, ?_⟩
  intro I τ _ _ _ P
  classical
  set C := L / m with hC
  have hCm : C * m = L := by rw [hC]; field_simp
  have hC0 : 0 ≤ C := by positivity
  have hl := P.loss_nonneg
  let J : I → Prop := fun i => C * P.loss < P.rate i
  obtain ⟨Ω', hne, hfix, hloss⟩ := P.exists_fix J
  have h1 := hK0 _ τ ((P.fix J Ω' hne hfix).map π)
  unfold Noisy.PriceIneq at h1
  change ∑ i : {i // J i}, d' (π (P.src i.1)) (π (P.dst i.1)) * P.rate i.1 ≤
    ∑ t, d' (π (P.tail t)) (π (P.head t)) * P.cost t + L * (P.fix J Ω' hne hfix).loss at h1
  have h2 := mul_le_mul_of_nonneg_left hloss hL
  -- only the messages in `J` count
  have h3 : ∑ i, d' (π (P.src i)) (π (P.dst i)) * P.left C i =
      ∑ i : {i // J i}, d' (π (P.src i.1)) (π (P.dst i.1)) * (P.rate i.1 - C * P.loss) := by
    rw [← Fintype.sum_subtype_add_sum_subtype J, sum_eq_zero (s := (univ : Finset {i // ¬ J i})),
      add_zero]
    · refine sum_congr rfl fun i _ => ?_
      have := i.2
      simp only [J] at this
      rw [Noisy.left, max_eq_left (by linarith)]
    · intro i _
      have := i.2
      simp only [J, not_lt] at this
      rw [Noisy.left, max_eq_right (by linarith), mul_zero]
  have hsum : 0 ≤ ∑ t, d' (π (P.tail t)) (π (P.head t)) * P.cost t :=
    sum_nonneg fun t _ => mul_nonneg (hd.nonneg _ _) (P.cost_nonneg t)
  rw [h3]
  by_cases hex : ∃ i : {i // J i}, π (P.src i.1) ≠ π (P.dst i.1)
  · obtain ⟨i, hi⟩ := hex
    have h4 : m ≤ ∑ i : {i // J i}, d' (π (P.src i.1)) (π (P.dst i.1)) :=
      (hmd _ _ hi).trans (single_le_sum
        (f := fun i : {i // J i} => d' (π (P.src i.1)) (π (P.dst i.1)))
        (fun i _ => hd.nonneg _ _) (mem_univ i))
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hC0 hl)
    have h6 : m * (C * P.loss) = L * P.loss := by rw [← hCm]; ring
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    linarith
  · push Not at hex
    rw [sum_eq_zero fun i _ => by rw [hex i, hd.self, zero_mul]]
    exact hsum

/-- Every extreme price has a constant. -/
theorem softPrice_of_extreme (hcomplete : Completeness Certified) {V : Type} [Fintype V]
    (hV : Fintype.card V ≤ 9) {d : V → V → ℝ} (h : Extreme d) : ∃ C, 0 ≤ C ∧ SoftPrice d C := by
  obtain ⟨W, π, d', hπ, hd', hpos, hdd⟩ := exists_quotient h
  classical
  haveI : Fintype W := Fintype.ofSurjective π hπ
  have hW : Fintype.card W ≤ 9 := (Fintype.card_le_of_surjective π hπ).trans hV
  have key : ∃ K, PriceLoss d' K := by
    by_cases h3 : 3 ≤ Fintype.card W
    · obtain ⟨D, ι, h1, h2, h4⟩ := extend_to_nine (9 - Fintype.card W) W d' hd' hpos h3 (by omega)
      obtain ⟨T, hT, σ, c, hc, e⟩ := hcomplete D h1 h2
      obtain ⟨K, hK⟩ : ∃ K, PriceLoss (Checker.dist T) K := by
        rcases hT with ⟨flow, c, h⟩ | ⟨c, h⟩
        exacts [Checker.check_loss h, Checker.checkGeneral_loss h]
      have h5 := ((hK.comap σ).smul hc.le).comap ι
      have e' : (fun x y => c * Checker.dist T (σ (ι x)) (σ (ι y))) = d' := by
        ext x y; rw [h4, e]
      exact ⟨_, by rwa [e'] at h5⟩
    by_cases h2 : Fintype.card W = 2
    · exact priceLoss_two h2 hd'.semi hpos
    · exfalso
      refine hd'.ne ?_
      haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      ext x y
      rw [Subsingleton.elim x y, hd'.semi.self]
      rfl
  obtain ⟨K, hK⟩ := key
  have := softPrice_of_loss hd'.semi hpos hK π
  rwa [show (fun x y => d' (π x) (π y)) = d by ext x y; rw [hdd]] at this

/-- One constant for all extreme prices: there are finitely many up to a factor. -/
theorem exists_uniform (hcomplete : Completeness Certified) {V : Type} [Fintype V]
    (hV : Fintype.card V ≤ 9) : ∃ C, 0 ≤ C ∧ ∀ d : V → V → ℝ, Extreme d → SoftPrice d C := by
  classical
  let tight : (V → V → ℝ) → Set (V × V × V) := fun d =>
    {q | d q.1 q.2.2 = d q.1 q.2.1 + d q.2.1 q.2.2}
  have h1 : ∀ T : Set (V × V × V), ∃ C, 0 ≤ C ∧ ∀ d, Extreme d → tight d = T → SoftPrice d C := by
    intro T
    by_cases hT : ∃ d, Extreme d ∧ tight d = T
    · obtain ⟨d, hd, hdT⟩ := hT
      obtain ⟨C, hC, hs⟩ := softPrice_of_extreme hcomplete hV hd
      refine ⟨C, hC, fun e he heT => ?_⟩
      obtain ⟨c, hc⟩ := hd.ray e ⟨he.semi.self, he.semi.symm, fun x y z h => by
        have : (x, y, z) ∈ tight d := h
        rw [hdT, ← heT] at this
        exact this⟩
      have hc0 : 0 ≤ c := by
        by_contra hn
        push Not at hn
        refine he.ne ?_
        ext x y
        have := he.semi.nonneg x y
        rw [hc] at this ⊢
        have h2 := hd.semi.nonneg x y
        exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hn.le h2) this
      intro I τ _ _ _ P
      have := mul_le_mul_of_nonneg_left (hs I τ P) hc0
      simp only [mul_sum, ← mul_assoc, ← hc] at this
      exact this
    · exact ⟨0, le_rfl, fun d hd hdT => absurd ⟨d, hd, hdT⟩ hT⟩
  choose C hC hs using h1
  refine ⟨∑ T, C T, sum_nonneg fun T _ => hC T, fun d hd => ?_⟩
  exact (hs (tight d) d hd rfl).mono hd.semi (single_le_sum (fun T _ => hC T) (mem_univ _))

/-- A linear inequality that holds for the extreme semimetrics holds for all semimetrics. -/
theorem linear_of_extreme {V : Type} [Fintype V] (φ : (V → V → ℝ) → ℝ) (hφ : IsLinearMap ℝ φ)
    (hc : Continuous φ) (H : ∀ d, Extreme d → φ d ≤ 0) (d : V → V → ℝ) (hd : Semimetric d) :
    φ d ≤ 0 := by
  have hcl : IsClosed {e | φ e ≤ 0} := isClosed_le hc continuous_const
  have hsub : base V ⊆ {e | φ e ≤ 0} := by
    rw [← closure_convexHull_extremePoints base_compact base_convex]
    exact closure_minimal (convexHull_min (fun e he => H e (extreme_of_mem he))
      (convex_halfSpace_le hφ 0)) hcl
  by_cases h0 : ∑ x, ∑ y, d x y = 0
  · have hz : d = 0 := by
      ext x y
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun x _ => sum_nonneg fun y _ => hd.nonneg x y)).1 h0 x (mem_univ x)
      exact (sum_eq_zero_iff_of_nonneg (fun y _ => hd.nonneg x y)).1 h1 y (mem_univ y)
    rw [hz, hφ.map_zero]
  · have hpos : 0 < ∑ x, ∑ y, d x y :=
      lt_of_le_of_ne (sum_nonneg fun x _ => sum_nonneg fun y _ => hd.nonneg x y) (Ne.symm h0)
    set s := ∑ x, ∑ y, d x y
    have hm : s⁻¹ • d ∈ base V := by
      have hi : 0 ≤ s⁻¹ := (inv_pos.2 hpos).le
      refine ⟨⟨fun x => by simp [hd.self], fun x y => by simp [hd.symm x y], fun x y z => ?_⟩, ?_⟩
      · have := mul_le_mul_of_nonneg_left (hd.tri x y z) hi
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact inv_mul_cancel₀ h0
    have h2 : φ (s⁻¹ • d) ≤ 0 := hsub hm
    rw [hφ.map_smul, smul_eq_mul] at h2
    by_contra hn
    push Not at hn
    exact absurd h2 (not_le.2 (mul_pos (inv_pos.2 hpos) hn))

/-- **One constant for all semimetrics on at most nine sites.** -/
theorem exists_constant (hcomplete : Completeness Certified) :
    ∃ C, 0 ≤ C ∧ ∀ {V : Type} [Fintype V], Fintype.card V ≤ 9 → ∀ d : V → V → ℝ, Semimetric d →
      SoftPrice d C := by
  obtain ⟨C, hC, h⟩ := exists_uniform hcomplete (V := Fin 9) (by simp)
  have h9 : ∀ d : Fin 9 → Fin 9 → ℝ, Semimetric d → SoftPrice d C := by
    intro d hd I τ _ _ _ P
    have := linear_of_extreme (fun e => ∑ i, e (P.src i) (P.dst i) * P.left C i -
      ∑ t, e (P.tail t) (P.head t) * P.cost t) ?_ (by fun_prop)
      (fun e he => sub_nonpos.2 (h e he I τ P)) d hd
    · exact sub_nonpos.1 this
    · constructor
      · intro x y
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        ring
      · intro c x
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_sub]
  refine ⟨C, hC, ?_⟩
  intro V _ hV d hd I τ _ _ _ P
  classical
  by_cases hne : Nonempty V
  · obtain ⟨ι⟩ : Nonempty (V ↪ Fin 9) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hV)
    let π : Fin 9 → V := Function.invFun ι
    have hπ : ∀ x, π (ι x) = x := Function.leftInverse_invFun ι.injective
    have := h9 (fun x y => d (π x) (π y))
      ⟨fun x => hd.self _, fun x y => hd.symm _ _, fun x y z => hd.tri _ _ _⟩ I τ (P.map ι)
    change ∑ i, d (π (ι (P.src i))) (π (ι (P.dst i))) * P.left C i ≤
      ∑ t, d (π (ι (P.tail t))) (π (ι (P.head t))) * P.cost t at this
    simpa only [hπ] using this
  · haveI : IsEmpty I := ⟨fun i => hne ⟨P.src i⟩⟩
    haveI : IsEmpty τ := ⟨fun t => hne ⟨P.tail t⟩⟩
    simp

end NineSites
