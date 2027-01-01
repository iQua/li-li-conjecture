import NineSites.Loss.SharpGeneral

set_option autoImplicit false

/-!
# Fewer than nine sites

A positive extreme semimetric on `3` to `8` sites extends to nine sites, one antipode at a time. The
certificate of the table on nine sites then serves for the smaller semimetric. Its charge has to be
compared with the maximal pairs of the smaller semimetric, and the checker has done this for every
set of sites that can arise.
-/
namespace NineSites
open Finset

/-- One more site, which is the antipode of an old one. -/
theorem extend_one_antipode {V : Type} [Fintype V] {d : V → V → ℝ} (hd : Extreme d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (h3 : 3 ≤ Fintype.card V) (h8 : Fintype.card V ≤ 8)
    {h : ℝ} (h0 : 0 < h) (hp : HalfPerimeter d h) :
    ∃ d' : Option V → Option V → ℝ, Extreme d' ∧ (∀ x y, x ≠ y → 0 < d' x y) ∧
      (∀ x y, d' (some x) (some y) = d x y) ∧ HalfPerimeter d' h ∧ ∃ s, d' none (some s) = h := by
  have hm := hd.semi
  obtain ⟨s, hs⟩ := exists_unpaired hd hpos h3 h8 h0 hp
  obtain ⟨s, u, v, hs, hsuv⟩ : ∃ s u v, (∀ x, d s x ≠ h) ∧ d s u + d u v + d s v = 2 * h := by
    by_cases ha : ∃ u v, d u v = h
    · obtain ⟨u, v, huv⟩ := ha
      refine ⟨s, u, v, hs, ?_⟩
      have h1 := hp.le s u v
      have h2 := hm.tri u s v
      have h3 := hm.symm u s
      linarith
    · push Not at ha
      obtain ⟨x, y, z, -, -, -, hh⟩ := hp.eq
      exact ⟨x, y, z, ha x, hh⟩
  refine ⟨addAntipode d h s, addAntipode_extreme hd hp hsuv, ?_, fun x y => rfl, ⟨?_, ?_⟩, s, ?_⟩
  · rintro (_ | x) (_ | y) hne <;> simp only [addAntipode]
    · exact absurd rfl hne
    · exact sub_pos.2 (lt_of_le_of_ne (hp.dist_le hm s y) (hs y))
    · exact sub_pos.2 (lt_of_le_of_ne (hp.dist_le hm s x) (hs x))
    · exact hpos x y (fun h => hne (by rw [h]))
  · rintro (_ | x) (_ | y) (_ | z) <;> simp only [addAntipode]
    · linarith
    · linarith [hm.nonneg s z]
    · linarith [hm.nonneg s y]
    · linarith [hm.tri y s z, hm.symm y s]
    · linarith [hm.nonneg s x]
    · linarith [hm.tri x s z, hm.symm x s]
    · linarith [hm.tri x s y, hm.symm x s]
    · exact hp.le x y z
  · obtain ⟨x, y, z, h1, h2, h3, e⟩ := hp.eq
    exact ⟨some x, some y, some z, by simpa using h1, by simpa using h2, by simpa using h3, e⟩
  · simp only [addAntipode]
    rw [hm.self, sub_zero]

/-- Extension to nine sites. Every new site has an antipode among the old ones. -/
theorem extend_to_nine_antipodes {h : ℝ} (h0 : 0 < h) (n : ℕ) : ∀ (V : Type) [Fintype V]
    (d : V → V → ℝ), Extreme d → (∀ x y, x ≠ y → 0 < d x y) → 3 ≤ Fintype.card V →
    Fintype.card V + n = 9 → HalfPerimeter d h →
    ∃ (D : Fin 9 → Fin 9 → ℝ) (ι : V → Fin 9), Extreme D ∧ (∀ x y, x ≠ y → 0 < D x y) ∧
      (∀ x y, d x y = D (ι x) (ι y)) ∧ HalfPerimeter D h ∧
      ∀ z, z ∉ Set.range ι → ∃ x, D z (ι x) = h := by
  induction n with
  | zero =>
    intro V _ d hd hpos _ hc hp
    let f : V ≃ Fin 9 := Fintype.equivFinOfCardEq (by omega)
    refine ⟨fun x y => d (f.symm x) (f.symm y), f, hd.comp_equiv f.symm, ?_, by simp, ⟨?_, ?_⟩, ?_⟩
    · exact fun x y hne => hpos _ _ (fun h => hne (f.symm.injective h))
    · exact fun x y z => hp.le _ _ _
    · obtain ⟨x, y, z, h1, h2, h3, e⟩ := hp.eq
      exact ⟨f x, f y, f z, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using e⟩
    · exact fun z hz => absurd (f.surjective z) hz
  | succ n ih =>
    intro V _ d hd hpos h3 hc hp
    obtain ⟨d', h1, h2, h4, hp', s, hs⟩ := extend_one_antipode hd hpos h3 (by omega) h0 hp
    obtain ⟨D, ι, a, b, c, hp'', e⟩ := ih (Option V) d' h1 h2 (by simp; omega) (by simp; omega) hp'
    refine ⟨D, fun x => ι (some x), a, b, fun x y => by rw [← h4, c], hp'', fun z hz => ?_⟩
    by_cases hz' : z ∈ Set.range ι
    · obtain ⟨_ | x, rfl⟩ := hz'
      · exact ⟨s, by rw [← c, hs]⟩
      · exact absurd ⟨x, rfl⟩ hz
    · obtain ⟨_ | x, hx⟩ := e z hz'
      · exfalso
        -- two antipodes of one site coincide
        have h5 := hp''.le z (ι none) (ι (some s))
        have h6 := b z (ι (some s)) fun h => hz' ⟨_, h.symm⟩
        rw [hx, ← c, hs] at h5
        linarith
      · exact ⟨x, hx⟩

/-- A pair that is maximal among the sites in `A`. -/
def MaxIn {W : Type} (d : W → W → ℝ) (A : Finset W) (x y : W) : Prop :=
  x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ∀ k ∈ A, k ≠ x → k ≠ y → d x k < d x y + d y k ∧ d y k < d x y + d x k

open Classical in
/-- Twice the total length of the maximal pairs among the sites in `A`. -/
noncomputable def totalIn {W : Type} [Fintype W] (d : W → W → ℝ) (A : Finset W) : ℝ :=
  ∑ x, ∑ y, if MaxIn d A x y then d x y else 0

/-- `A` contains an antipode of every site outside it: a site such that all sites lie between the
two. -/
def Antipodes {W : Type} (d : W → W → ℝ) (A : Finset W) : Prop :=
  ∀ z, z ∉ A → ∃ s ∈ A, z ≠ s ∧ ∀ k, d z k + d k s = d z s

/-- The total of the restriction of a multiple of `d` to the image of `j`. -/
theorem total_restrict {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] {e : V → V → ℝ}
    {d : W → W → ℝ} {j : V → W} (hj : Function.Injective j) {c : ℝ} (hc : 0 < c)
    (he : ∀ x y, e x y = c * d (j x) (j y)) : total e = c * totalIn d (univ.image j) := by
  classical
  have hmem : ∀ x, j x ∈ univ.image j := fun x => mem_image_of_mem _ (mem_univ x)
  have hmax : ∀ x y, Maximal' e x y ↔ MaxIn d (univ.image j) (j x) (j y) := by
    intro x y
    have hs : ∀ a b r : ℝ, c * a < c * b + c * r ↔ a < b + r := fun a b r => by
      rw [← mul_add]; exact mul_lt_mul_iff_right₀ hc
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hmem x, hmem y, hj.ne h1, fun k hk hx hy => ?_⟩
      obtain ⟨k, -, rfl⟩ := mem_image.1 hk
      have := h2 k (fun h => hx (by rw [h])) (fun h => hy (by rw [h]))
      simpa only [he, hs] using this
    · rintro ⟨-, -, h1, h2⟩
      refine ⟨fun h => h1 (by rw [h]), fun k hx hy => ?_⟩
      simpa only [he, hs] using h2 _ (hmem k) (hj.ne hx) (hj.ne hy)
  unfold total totalIn
  rw [mul_sum]
  refine Fintype.sum_of_injective j hj _ _ (fun a ha => ?_) (fun x => ?_)
  · rw [sum_eq_zero, mul_zero]
    intro b _
    refine if_neg fun h => ha ?_
    obtain ⟨x, -, hx⟩ := mem_image.1 h.1
    exact ⟨x, hx⟩
  · rw [mul_sum]
    refine Fintype.sum_of_injective j hj _ _ (fun b hb => ?_) (fun y => ?_)
    · rw [if_neg, mul_zero]
      intro h
      obtain ⟨y, -, hy⟩ := mem_image.1 h.2.1
      exact hb ⟨y, hy⟩
    · simp only [hmax, he]
      split_ifs <;> simp

namespace Checker

/-! ### The comparison made by the checker -/

theorem exists_mask (A : Finset (Fin 9)) : ∃ a < 512, toSet a = A := by
  refine ⟨or9 fun i => if i ∈ A then 1 <<< i.val else 0, or9_lt fun u => ?_, ?_⟩
  · split_ifs; exacts [single_lt u, by norm_num]
  · ext i
    rw [mem_toSet]
    unfold mem
    rw [testBit_or9]
    constructor
    · rintro ⟨v, h⟩
      split_ifs at h with hv
      · rwa [← (testBit_single v i).1 h]
      · simp at h
    · intro h
      exact ⟨i, by rw [if_pos h]; exact (testBit_single i i).2 rfl⟩

theorem mem_antipodes {D : Table} {z s : Fin 9} (hne : z ≠ s)
    (h : ∀ k, dist D z k + dist D k s = dist D z s) : mem (antipodes D z) s = true := by
  unfold antipodes mem
  rw [testBit_or9]
  refine ⟨s, ?_⟩
  rw [if_pos]
  · exact (testBit_single s s).2 rfl
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, all9_iff, beq_iff_eq]
    refine ⟨hne, fun k => ?_⟩
    have := h k
    unfold dist at this
    exact_mod_cast this

theorem isMaxIn_iff (D : Table) (a : Nat) (x y : Fin 9) :
    isMaxIn D a x y = true ↔ MaxIn (dist D) (toSet a) x y := by
  have h : ∀ p q r : Nat, p < q + r ↔ (p : ℝ) < q + r := fun p q r => by
    rw [← Nat.cast_add, Nat.cast_lt]
  simp only [isMaxIn, MaxIn, Bool.and_eq_true, bne_iff_ne, ne_eq, all9_iff, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, mem_toSet, dist, h]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, h3, fun k hk hx hy => ?_⟩
    rcases h4 k with ((h | h) | h) | h
    · rw [hk] at h; exact absurd h (by simp)
    · exact absurd h hx
    · exact absurd h hy
    · exact h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, fun k => ?_⟩
    by_cases hk : mem a k = true
    · by_cases hx : k = x
      · exact Or.inl (Or.inl (Or.inr hx))
      · by_cases hy : k = y
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (h4 k hk hx hy)
    · exact Or.inl (Or.inl (Or.inl (by simpa using hk)))

theorem add9_eq (f : Fin 9 → Nat) : add9 f = ∑ i, f i := by
  simp only [add9, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

theorem span_cast (D : Table) (a : Nat) : ((span D a : ℕ) : ℝ) = totalIn (dist D) (toSet a) := by
  unfold span totalIn
  simp only [add9_eq]
  push_cast
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : isMaxIn D a x y = true
  · rw [if_pos h, if_pos ((isMaxIn_iff D a x y).1 h)]; rfl
  · rw [if_neg h, if_neg fun h' => h ((isMaxIn_iff D a x y).2 h')]

theorem within_sound {D : Table} {q a : Nat} (ha : 0 < a) (h : within D q a = true)
    (A : Finset (Fin 9)) (hA : Antipodes (dist D) A) :
    (q : ℝ) / a ≤ totalIn (dist D) A := by
  obtain ⟨m, hm, rfl⟩ := exists_mask A
  have h1 := (List.all_eq_true.1 h) m (List.mem_range.2 hm)
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  have h2 := h1.resolve_left ?_
  · rw [div_le_iff₀ (by exact_mod_cast ha), mul_comm, ← span_cast]
    exact_mod_cast h2
  · rw [Bool.not_eq_false, all9_iff]
    intro z
    rw [Bool.or_eq_true]
    by_cases hz : mem m z = true
    · exact Or.inl hz
    refine Or.inr ?_
    obtain ⟨s, hs, hne, h3⟩ := hA z (by simpa using hz)
    have h4 := mem_antipodes hne h3
    rw [mem_toSet] at hs
    have h5 : #[antipodes D 0, antipodes D 1, antipodes D 2, antipodes D 3, antipodes D 4,
        antipodes D 5, antipodes D 6, antipodes D 7, antipodes D 8].getD z.val 0 = antipodes D z := by
      fin_cases z <;> rfl
    rw [bne_iff_ne, h5]
    intro h6
    have h7 : (antipodes D z &&& m).testBit s.val = true := by
      rw [Nat.testBit_and]; exact Bool.and_eq_true_iff.2 ⟨h4, hs⟩
    rw [h6] at h7
    simp at h7

/-- Tables with an accepted certificate whose charge is at most twice the total length of the
maximal pairs, also after leaving out sites with an antipode. -/
def Charged : Set Table :=
  {T | (∃ flow c, checkSharpWith flow T c = true) ∨ ∃ c, checkGeneralSharp T c = true}

theorem Charged.sound {T : Table} (h : T ∈ Charged) : ∃ K, PriceLoss (dist T) K ∧
    ∀ A, Antipodes (dist T) A → K ≤ totalIn (dist T) A := by
  rcases h with ⟨flow, c, h⟩ | ⟨c, h⟩
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 h
    refine ⟨_, check_charge h1, fun A hA => within_sound ?_ h2 A hA⟩
    unfold checkWith at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.2
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 h
    refine ⟨_, checkGeneral_charge h1, fun A hA => within_sound ?_ h2 A hA⟩
    unfold checkGeneral at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.2

theorem Charged.certified {T : Table} (h : T ∈ Charged) : T ∈ Certified := by
  rcases h with ⟨flow, c, h⟩ | ⟨c, h⟩
  · exact Or.inl ⟨flow, c, ((Bool.and_eq_true_iff).1 h).1⟩
  · exact Or.inr ⟨c, ((Bool.and_eq_true_iff).1 h).1⟩

end Checker

/-- **The constant two for one price.** The error of a positive extreme semimetric on at most nine
sites is at most twice the total length of its maximal pairs. -/
theorem priceLoss_total (hcomplete : Completeness Checker.Charged) {W : Type} [Fintype W]
    [DecidableEq W] (hW : Fintype.card W ≤ 9) {d : W → W → ℝ} (hd : Extreme d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) : PriceLoss d (total d) := by
  by_cases h3 : 3 ≤ Fintype.card W
  · obtain ⟨h, h0, hp⟩ := exists_halfPerimeter hd.semi hpos h3
    obtain ⟨D, ι, h1, h2, h4, hp', hz⟩ :=
      extend_to_nine_antipodes h0 (9 - Fintype.card W) W d hd hpos h3 (by omega) hp
    obtain ⟨T, hT, σ, c, hc, e⟩ := hcomplete D h1 h2
    obtain ⟨K, hK, hle⟩ := Checker.Charged.sound hT
    have he : ∀ x y, d x y = c * Checker.dist T (σ (ι x)) (σ (ι y)) := fun x y => by rw [h4, e]
    have hj : Function.Injective fun x => σ (ι x) := fun x y hxy => by
      by_contra hne
      have := hpos x y hne
      rw [h4, σ.injective hxy, h1.semi.self] at this
      exact lt_irrefl _ this
    have h5 := ((hK.comap σ).smul hc.le).comap ι
    have e' : (fun x y => c * Checker.dist T (σ (ι x)) (σ (ι y))) = d := by
      ext x y; rw [he]
    have h6 : PriceLoss d (c * K) := by rwa [e'] at h5
    refine h6.mono ?_
    rw [total_restrict hj hc he]
    refine mul_le_mul_of_nonneg_left (hle _ fun z hz' => ?_) hc.le
    obtain ⟨z, rfl⟩ := σ.surjective z
    obtain ⟨x, hx⟩ := hz z fun ⟨x, hx⟩ => hz' (mem_image.2 ⟨x, mem_univ x, by rw [hx]⟩)
    refine ⟨σ (ι x), mem_image_of_mem _ (mem_univ x), fun h => ?_, fun k => ?_⟩
    · rw [σ.injective h, h1.semi.self] at hx
      exact h0.ne hx
    · obtain ⟨k, rfl⟩ := σ.surjective k
      have h7 := hp'.le z k (ι x)
      have h8 := h1.semi.tri z k (ι x)
      have h9 : D z k + D k (ι x) = D z (ι x) := by linarith
      rw [e, e, e, ← mul_add] at h9
      exact mul_left_cancel₀ hc.ne' h9
  by_cases h2 : Fintype.card W = 2
  · exact priceLoss_two_total h2 hd.semi hpos
  · exfalso
    refine hd.ne ?_
    haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    ext x y
    rw [Subsingleton.elim x y, hd.semi.self]
    rfl

end NineSites
