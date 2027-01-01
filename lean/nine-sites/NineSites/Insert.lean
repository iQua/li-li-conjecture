import NineSites.Threshold

set_option autoImplicit false

/-!
# Inserting inequalities

`Covers E W L`: the members of `L` lie in the cone and every ray is a positive multiple of one of
them. `covers_insert` is the step of the double description method. A pair of members may be
skipped if its common zero set is too small, or if it lies properly in the zero set of a member
that has neither of the two zero sets.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

structure Covers (E : Submodule ℝ (J → ℝ)) (W : Finset J) (L : Set (J → ℝ)) : Prop where
  mem : ∀ a ∈ L, a ∈ E
  nonneg : ∀ a ∈ L, ∀ j ∈ W, 0 ≤ a j
  ray : ∀ y, Ray E W y → ∃ a ∈ L, ∃ c : ℝ, 0 < c ∧ ∀ j ∈ W, y j = c * a j

omit [Fintype J] in
/-- In the plane of two adjacent rays, a third member of the cone with more zeros is one of
them. -/
theorem plane_third {p q c : J → ℝ} (hp : p ∈ E) (hq : q ∈ E) (hp0 : ∀ j ∈ W, 0 ≤ p j)
    (hq0 : ∀ j ∈ W, 0 ≤ q j)
    (hplane : ∀ w ∈ E, (∀ j ∈ zset W p ∩ zset W q, w j = 0) → ∃ a b : ℝ, ∀ j ∈ W, w j = a * p j + b * q j)
    {k l : J} (hk : k ∈ W) (hpk : p k = 0) (hqk : q k ≠ 0) (hl : l ∈ W) (hql : q l = 0)
    (hpl : p l ≠ 0) (hc : c ∈ E) (hc0 : ∀ j ∈ W, 0 ≤ c j)
    (hss : zset W p ∩ zset W q ⊂ zset W c) (hne : ∃ j ∈ W, c j ≠ 0) :
    zset W c = zset W p ∨ zset W c = zset W q := by
  obtain ⟨a, b, hab⟩ := hplane c hc fun j hj => (mem_zset.1 (hss.1 hj)).2
  have hb : 0 ≤ b := by
    have h := hc0 k hk
    rw [hab k hk, hpk, mul_zero, zero_add] at h
    exact nonneg_of_mul_nonneg_left h (lt_of_le_of_ne (hq0 k hk) hqk.symm)
  have ha : 0 ≤ a := by
    have h := hc0 l hl
    rw [hab l hl, hql, mul_zero, add_zero] at h
    exact nonneg_of_mul_nonneg_left h (lt_of_le_of_ne (hp0 l hl) hpl.symm)
  rcases ha.eq_or_lt with h | ha
  · exact Or.inr (zset_of_mul hne (a := b) fun j hj => by rw [hab j hj, ← h]; ring)
  rcases hb.eq_or_lt with h | hb
  · exact Or.inl (zset_of_mul hne (a := a) fun j hj => by rw [hab j hj, ← h]; ring)
  refine absurd ?_ hss.2
  intro j hj
  obtain ⟨hj, h0⟩ := mem_zset.1 hj
  rw [hab j hj] at h0
  have h1 := mul_nonneg ha.le (hp0 j hj)
  have h2 := mul_nonneg hb.le (hq0 j hj)
  exact mem_inter.2 ⟨mem_zset.2 ⟨hj, (mul_eq_zero.1 (by linarith : a * p j = 0)).resolve_left ha.ne'⟩,
    mem_zset.2 ⟨hj, (mul_eq_zero.1 (by linarith : b * q j = 0)).resolve_left hb.ne'⟩⟩

/-- Imposing equalities lowers the dimension by at most their number. -/
theorem dim_face_ge (σ : Finset J) (hσ : σ ⊆ W) : dim E W ≤ dim (face E σ) W + σ.card := by
  let f : (W → ℝ) →ₗ[ℝ] (σ → ℝ) := LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, hσ j.2⟩
  let g := f.domRestrict (E.map (res W))
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := Submodule.finrank_le (LinearMap.range g)
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  have h3 : finrank ℝ (LinearMap.ker g) ≤ dim (face E σ) W := by
    have hle : (LinearMap.ker g).map (E.map (res W)).subtype ≤ (face E σ).map (res W) := by
      rintro _ ⟨⟨_, x, hx, rfl⟩, h, rfl⟩
      exact ⟨x, mem_face.2 ⟨hx, fun j hj => congrFun (LinearMap.mem_ker.1 h) ⟨j, hj⟩⟩, rfl⟩
    have := Submodule.finrank_mono hle
    rwa [(LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (Submodule.injective_subtype _) (LinearMap.ker g))).symm] at this
  have h4 : finrank ℝ (E.map (res W)) = dim E W := rfl
  omega

omit [Fintype J] in
/-- A ray of the cone after insertion of `r` that is not an old ray lies between two old ones. -/
theorem crossing {r : J} (hr : ∀ y ∈ E, (∀ j ∈ W, y j = 0) → y r = 0) {y : J → ℝ}
    (hy : Ray E (insert r W) y) (hn : ¬ Ray E W y) :
    ∃ p q, ∃ c : ℝ, Ray E W p ∧ Ray E W q ∧ 0 < c ∧ p r = 1 ∧ q r = -1 ∧
      (∀ j ∈ insert r W, y j = c * (p j + q j)) ∧
      (∀ w ∈ E, (∀ j ∈ zset W p ∩ zset W q, w j = 0) → ∃ a b : ℝ, ∀ j ∈ W, w j = a * p j + b * q j) ∧
      (∃ k ∈ W, p k = 0 ∧ q k ≠ 0) ∧ (∃ l ∈ W, q l = 0 ∧ p l ≠ 0) := by
  classical
  have hrW : r ∉ W := fun h => hn (by rwa [insert_eq_of_mem h] at hy)
  have hyW : ∃ j ∈ W, y j ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨j, hj, hne⟩ := hy.ne
    rcases mem_insert.1 hj with rfl | hj
    · exact hne (hr y hy.mem h)
    · exact hne (h j hj)
  have hnn : ∀ j ∈ W, 0 ≤ y j := fun j hj => hy.nonneg j (mem_insert_of_mem hj)
  obtain ⟨z, hz, hz0, hzy⟩ : ∃ z ∈ E, (∀ j ∈ W, y j = 0 → z j = 0) ∧
      ∀ a : ℝ, ¬ ∀ j ∈ W, z j = a * y j := by
    by_contra h
    push Not at h
    exact hn ⟨hy.mem, hnn, hyW, h⟩
  have hyr : y r = 0 := by
    by_contra h
    obtain ⟨a, ha⟩ := hy.ray z hz fun j hj h0 => by
      rcases mem_insert.1 hj with rfl | hj
      · exact absurd h0 h
      · exact hz0 j hj h0
    exact hzy a fun j hj => ha j (mem_insert_of_mem hj)
  have hzr : z r ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := hy.ray z hz fun j hj h0 => by
      rcases mem_insert.1 hj with rfl | hj
      · exact h
      · exact hz0 j hj h0
    exact hzy a fun j hj => ha j (mem_insert_of_mem hj)
  -- the general solution is a combination of `y` and `z`
  have hsol : ∀ w ∈ E, (∀ j ∈ W, y j = 0 → w j = 0) → ∃ a b : ℝ, ∀ j ∈ W, w j = a * y j + b * z j := by
    intro w hw h0
    obtain ⟨a, ha⟩ := hy.ray (w - (w r / z r) • z) (E.sub_mem hw (E.smul_mem _ hz)) fun j hj h => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases mem_insert.1 hj with rfl | hj
      · rw [div_mul_cancel₀ _ hzr, sub_self]
      · rw [h0 j hj h, hz0 j hj h, mul_zero, sub_zero]
    refine ⟨a, w r / z r, fun j hj => ?_⟩
    have := ha j (mem_insert_of_mem hj)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  -- the end in the direction with value `e` at `r`
  have side : ∀ e : ℝ, e ≠ 0 → ∃ p m, Ray E W p ∧ p r = e ∧ (∀ j, p j = e / z r * z j - m * y j) ∧
      ∃ k ∈ W, y k ≠ 0 ∧ p k = 0 := by
    intro e he
    obtain ⟨k, hk, hmin⟩ := (W.filter fun j => y j ≠ 0).exists_min_image
      (fun j => (e / z r * z j) / y j)
      (by obtain ⟨j, hj, h⟩ := hyW; exact ⟨j, mem_filter.2 ⟨hj, h⟩⟩)
    obtain ⟨hkW, hk0⟩ := mem_filter.1 hk
    set m := (e / z r * z k) / y k with hm
    have hmk : m * y k = e / z r * z k := div_mul_cancel₀ _ hk0
    have hpE : (fun j => e / z r * z j - m * y j) ∈ E :=
      E.sub_mem (E.smul_mem (e / z r) hz) (E.smul_mem m hy.mem)
    have hpr : e / z r * z r - m * y r = e := by rw [hyr, div_mul_cancel₀ _ hzr]; ring
    refine ⟨fun j => e / z r * z j - m * y j, m, ⟨hpE, fun j hj => ?_, ?_, fun w hw h0 => ?_⟩,
      hpr, fun j => rfl, k, hkW, hk0, by simp only [hmk, sub_self]⟩
    · by_cases h : y j = 0
      · simp only [h, hz0 j hj h, mul_zero, sub_zero, le_refl]
      · have := (le_div_iff₀ (lt_of_le_of_ne (hnn j hj) (Ne.symm h))).1
          (hmin j (mem_filter.2 ⟨hj, h⟩))
        linarith
    · by_contra h
      push Not at h
      exact he (hpr ▸ hr _ hpE h)
    · obtain ⟨a, b, hab⟩ := hsol w hw fun j hj h => h0 j hj (by
        simp only [h, hz0 j hj h, mul_zero, sub_zero])
      have h1 := hab k hkW
      rw [h0 k hkW (by simp only [hmk, sub_self])] at h1
      have h2 : e / z r ≠ 0 := div_ne_zero he hzr
      refine ⟨b / (e / z r), fun j hj => ?_⟩
      have h3 : a * y k = -(b / (e / z r) * m) * y k := by
        have : b / (e / z r) * (e / z r * z k) = b * z k := by
          rw [← mul_assoc, div_mul_cancel₀ _ h2]
        rw [neg_mul, mul_assoc, hmk, this]; linarith
      have h4 : a = -(b / (e / z r) * m) := mul_right_cancel₀ hk0 h3
      have h5 : b / (e / z r) * (e / z r) = b := div_mul_cancel₀ _ h2
      rw [hab j hj, h4]
      linear_combination (-(z j)) * h5
  obtain ⟨p, m, hp, hpr, hpv, k, hkW, hyk, hpk⟩ := side 1 one_ne_zero
  obtain ⟨q, n, hq, hqr, hqv, l, hlW, hyl, hql⟩ := side (-1) (by norm_num)
  have hsum : ∀ j, p j + q j = -(m + n) * y j := fun j => by
    rw [hpv, hqv]; ring
  have hmn : 0 < -(m + n) := by
    have hyk0 : 0 < y k := lt_of_le_of_ne (hnn k hkW) (Ne.symm hyk)
    have h1 : 0 ≤ -(m + n) * y k := by
      rw [← hsum]; exact add_nonneg (hp.nonneg k hkW) (hq.nonneg k hkW)
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 hyk0) fun h => ?_
    have h2 : ∀ j ∈ W, p j = 0 := fun j hj => by
      have := hsum j
      rw [← h, zero_mul] at this
      linarith [hp.nonneg j hj, hq.nonneg j hj]
    have := hr p hp.mem h2
    rw [hpr] at this
    exact one_ne_zero this
  have hcom : ∀ j ∈ W, y j = 0 ↔ j ∈ zset W p ∩ zset W q := by
    intro j hj
    rw [mem_inter, mem_zset, mem_zset]
    constructor
    · intro h
      have := hsum j
      rw [h, mul_zero] at this
      exact ⟨⟨hj, by linarith [hp.nonneg j hj, hq.nonneg j hj]⟩, hj,
        by linarith [hp.nonneg j hj, hq.nonneg j hj]⟩
    · rintro ⟨⟨_, h1⟩, _, h2⟩
      have := hsum j
      rw [h1, h2, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hmn.ne'
  refine ⟨p, q, 1 / -(m + n), hp, hq, one_div_pos.2 hmn, hpr, hqr, fun j _ => ?_, ?_,
    ⟨k, hkW, hpk, fun h => ?_⟩, ⟨l, hlW, hql, fun h => ?_⟩⟩
  · rw [hsum, ← mul_assoc, one_div_mul_cancel hmn.ne', one_mul]
  · intro w hw h0
    obtain ⟨a, b, hab⟩ := hsol w hw fun j hj h => h0 j ((hcom j hj).1 h)
    -- express `y` and `z` by `p` and `q`
    refine ⟨b * z r + (a - b * z r * -m) / -(m + n), (a - b * z r * -m) / -(m + n), fun j hj => ?_⟩
    have h1 : (a - b * z r * -m) / -(m + n) * -(m + n) = a - b * z r * -m :=
      div_mul_cancel₀ _ hmn.ne'
    have h2 : z j = z r * (p j + m * y j) := by
      rw [hpv]; field_simp; ring
    rw [hab j hj, h2]
    linear_combination (-(y j)) * h1 - (a - b * z r * -m) / -(m + n) * hsum j
  · have := hsum k
    rw [hpk, h, add_zero] at this
    exact hyk ((mul_eq_zero.1 this.symm).resolve_left hmn.ne')
  · have := hsum l
    rw [hql, h, add_zero] at this
    exact hyl ((mul_eq_zero.1 this.symm).resolve_left hmn.ne')

/-- A pair that need not be combined. -/
def Skip (E : Submodule ℝ (J → ℝ)) (W : Finset J) (L : Set (J → ℝ)) (a b : J → ℝ) : Prop :=
  (zset W a ∩ zset W b).card + 2 < dim E W ∨ ∃ c ∈ L, (∃ j ∈ W, c j ≠ 0) ∧
    zset W a ∩ zset W b ⊂ zset W c ∧ zset W c ≠ zset W a ∧ zset W c ≠ zset W b

/-- **Insertion of a row.** -/
theorem covers_insert {L L' : Set (J → ℝ)} (hL : Covers E W L) {r : J}
    (hr : ∀ y ∈ E, (∀ j ∈ W, y j = 0) → y r = 0) (hmem : ∀ a ∈ L', a ∈ E)
    (hnn : ∀ a ∈ L', ∀ j ∈ insert r W, 0 ≤ a j) (hold : ∀ a ∈ L, 0 ≤ a r → a ∈ L')
    (hnew : ∀ a ∈ L, ∀ b ∈ L, 0 < a r → b r < 0 → Skip E W L a b ∨
      ∃ n ∈ L', ∃ c : ℝ, 0 < c ∧ ∀ j ∈ insert r W, n j = c * (-b r * a j + a r * b j)) :
    Covers E (insert r W) L' := by
  refine ⟨hmem, hnn, fun y hy => ?_⟩
  -- proportionality on `W` extends to `r`
  have ext : ∀ {x a : J → ℝ} {c : ℝ}, x ∈ E → a ∈ E → (∀ j ∈ W, x j = c * a j) →
      ∀ j ∈ insert r W, x j = c * a j := by
    intro x a c hx ha h j hj
    rcases mem_insert.1 hj with rfl | hj
    · have := hr (x - c • a) (E.sub_mem hx (E.smul_mem c ha)) fun j hj => by simp [h j hj]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · exact h j hj
  by_cases hold' : Ray E W y
  · obtain ⟨a, ha, c, hc, h⟩ := hL.ray y hold'
    have h' := ext hy.mem (hL.mem a ha) h
    refine ⟨a, hold a ha ?_, c, hc, h'⟩
    have h1 := hy.nonneg r (mem_insert_self _ _)
    rw [h' r (mem_insert_self _ _)] at h1
    exact nonneg_of_mul_nonneg_right h1 hc
  obtain ⟨p, q, g, hp, hq, hg, hpr, hqr, hyv, hplane, ⟨k, hk, hpk, hqk⟩, l, hl, hql, hpl⟩ :=
    crossing hr hy hold'
  obtain ⟨a, ha, c, hc, hca⟩ := hL.ray p hp
  obtain ⟨b, hb, d, hd, hdb⟩ := hL.ray q hq
  have hca' := ext hp.mem (hL.mem a ha) hca
  have hdb' := ext hq.mem (hL.mem b hb) hdb
  have har := hca' r (mem_insert_self _ _)
  have hbr := hdb' r (mem_insert_self _ _)
  rw [hpr] at har
  rw [hqr] at hbr
  have har0 : 0 < a r := by
    by_contra h; push Not at h; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have hbr0 : b r < 0 := by
    by_contra h; push Not at h; linarith [mul_nonneg hd.le h]
  have hza : zset W a = zset W p := (zset_of_mul hp.ne hca).symm
  have hzb : zset W b = zset W q := (zset_of_mul hq.ne hdb).symm
  rcases hnew a ha b hb har0 hbr0 with hskip | ⟨n, hn, e, he, hnv⟩
  · exfalso
    rcases hskip with hcard | ⟨c', hc', hne, hss, h1, h2⟩
    · rw [hza, hzb] at hcard
      have h3 := dim_face_ge (E := E) (W := W) (zset W p ∩ zset W q)
        (inter_subset_left.trans (zset_subset W p))
      have hpq : ∀ a : ℝ, ¬ ∀ j ∈ W, q j = a * p j := fun a h => by
        have := h k hk; rw [hpk, mul_zero] at this; exact hqk this
      have h4 := (dim_two_iff (mem_face_left (y := q) hp.mem) (mem_face_right (x := p) hq.mem)
        hp.ne hpq).2 fun w hw => hplane w hw.1 hw.2
      omega
    · rw [hza, hzb] at hss
      rcases plane_third hp.mem hq.mem hp.nonneg hq.nonneg hplane hk hpk hqk hl hql hpl
        (hL.mem c' hc') (hL.nonneg c' hc') hss hne with h | h
      · exact h1 (h.trans hza.symm)
      · exact h2 (h.trans hzb.symm)
  · refine ⟨n, hn, g * (c * d) / e, div_pos (mul_pos hg (mul_pos hc hd)) he, fun j hj => ?_⟩
    rw [hyv j hj, hnv j hj, hca' j hj, hdb' j hj]
    have e1 : g * (c * d) / e * (e * (-b r * a j + a r * b j)) =
        g * (c * d) * (-b r * a j + a r * b j) := by
      rw [← mul_assoc, div_mul_cancel₀ _ he.ne']
    rw [e1]
    linear_combination (-(g * c * a j)) * hbr + (g * d * b j) * har

/-- **Start.** `B` is a set of rows with a dual family. -/
theorem covers_base {B : Finset J} (v : J → J → ℝ) (hv : ∀ i ∈ B, v i ∈ E)
    (h1 : ∀ i ∈ B, 0 < v i i) (h0 : ∀ i ∈ B, ∀ j ∈ B, j ≠ i → v i j = 0) :
    Covers E B (v '' ↑B) := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩; exact hv i hi
  · rintro _ ⟨i, hi, rfl⟩ j hj
    by_cases h : j = i
    · subst h; exact (h1 j hj).le
    · exact (h0 i hi j hj h).ge
  · obtain ⟨i, hi, hne⟩ := hy.ne
    have hyi : 0 < y i := lt_of_le_of_ne (hy.nonneg i hi) (Ne.symm hne)
    -- `v i` vanishes where `y` does
    obtain ⟨c, hc⟩ := hy.ray (v i) (hv i hi) fun j hj h => h0 i hi j hj fun e => hne (e ▸ h)
    have h2 := hc i hi
    have hc0 : 0 < c := by
      by_contra h; push Not at h
      linarith [h1 i hi, mul_nonpos_of_nonpos_of_nonneg h hyi.le]
    refine ⟨v i, ⟨i, hi, rfl⟩, 1 / c, one_div_pos.2 hc0, fun j hj => ?_⟩
    rw [hc j hj, ← mul_assoc, one_div_mul_cancel hc0.ne', one_mul]

end NineSites.Cone
