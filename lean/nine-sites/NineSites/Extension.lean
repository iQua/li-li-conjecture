import NineSites.Extreme
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

/-!
# Extending positive extreme semimetrics

A positive extreme semimetric on `3 ≤ m ≤ 8` sites is the restriction of a positive extreme
semimetric on `m + 1` sites. Distances are not normalized: `h` is half the largest perimeter, and
two sites are antipodal when their distance is `h`.
-/
namespace NineSites
open Finset
variable {V : Type}

/-- `h` is half the largest perimeter of a triangle. -/
structure HalfPerimeter (d : V → V → ℝ) (h : ℝ) : Prop where
  le : ∀ x y z, d x y + d y z + d x z ≤ 2 * h
  eq : ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ d x y + d y z + d x z = 2 * h

theorem exists_halfPerimeter [Fintype V] {d : V → V → ℝ} (hd : Semimetric d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (hc : 3 ≤ Fintype.card V) : ∃ h, 0 < h ∧ HalfPerimeter d h := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (by omega : 2 < Fintype.card V)
  let G : Finset (V × V × V) := univ.filter fun q => q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2
  have hG : G.Nonempty := ⟨(a, b, c), by simp [G, hab, hac, hbc]⟩
  obtain ⟨⟨x, y, z⟩, hm, hmax⟩ := G.exists_max_image
    (fun q => d q.1 q.2.1 + d q.2.1 q.2.2 + d q.1 q.2.2) hG
  simp only [G, mem_filter, mem_univ, true_and] at hm
  have hle : ∀ p q r, p ≠ q → q ≠ r → p ≠ r →
      d p q + d q r + d p r ≤ d x y + d y z + d x z := fun p q r h1 h2 h3 =>
    hmax (p, q, r) (by simp [G, h1, h2, h3])
  have h0 : 0 < d x y + d y z + d x z := by
    have := hpos x y hm.1
    have := hpos y z hm.2.1
    have := hpos x z hm.2.2
    linarith
  -- a pair is at most half of some perimeter
  have hpair : ∀ p q, 2 * d p q ≤ d x y + d y z + d x z := by
    intro p q
    by_cases hpq : p = q
    · subst hpq; rw [hd.self]; linarith
    · obtain ⟨r, hr⟩ : ∃ r, r ∉ ({p, q} : Finset V) := by
        by_contra hn
        push_neg at hn
        have h1 : Fintype.card V ≤ ({p, q} : Finset V).card :=
          card_le_card (fun r _ => hn r)
        have h2 : ({p, q} : Finset V).card ≤ 2 := card_le_two
        omega
      simp only [mem_insert, mem_singleton, not_or] at hr
      have h1 := hle p r q (Ne.symm hr.1) hr.2 hpq
      have h2 := hd.tri p r q
      linarith
  refine ⟨(d x y + d y z + d x z) / 2, by linarith, ⟨fun p q r => ?_, x, y, z, hm.1, hm.2.1, hm.2.2,
    by ring⟩⟩
  by_cases h1 : p = q
  · subst h1; have := hpair p r; rw [hd.self]; linarith
  by_cases h2 : q = r
  · subst h2; have := hpair p q; rw [hd.self]; linarith
  by_cases h3 : p = r
  · subst h3; have := hpair p q; rw [hd.self, hd.symm q p]; linarith
  have := hle p q r h1 h2 h3
  linarith

theorem HalfPerimeter.dist_le {d : V → V → ℝ} (hd : Semimetric d) {h : ℝ}
    (hp : HalfPerimeter d h) (x y : V) : d x y ≤ h := by
  have := hp.le x y y
  rw [hd.self] at this
  linarith

/-- Adjoin an antipode of `s`. -/
def addAntipode (d : V → V → ℝ) (h : ℝ) (s : V) : Option V → Option V → ℝ
  | some x, some y => d x y
  | some x, none => h - d s x
  | none, some y => h - d s y
  | none, none => 0

theorem addAntipode_extreme {d : V → V → ℝ} (hd : Extreme d) {h : ℝ} (hp : HalfPerimeter d h)
    {s u v : V} (hs : d s u + d u v + d s v = 2 * h) : Extreme (addAntipode d h s) := by
  have hm := hd.semi
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | x)
    · rfl
    · exact hm.self x
  · rintro (_ | x) (_ | y) <;> simp only [addAntipode]
    exact hm.symm x y
  · rintro (_ | x) (_ | y) (_ | z) <;> simp only [addAntipode]
    · simp
    · simp
    · have := hp.dist_le hm s y; linarith
    · have := hm.tri s y z; have := hm.tri s z y; have := hm.symm y z; linarith
    · simp
    · have := hp.le x s z; have := hm.symm x s; linarith
    · have := hm.tri s x y; linarith
    · exact hm.tri x y z
  · intro h0
    refine hd.ne ?_
    ext x y
    exact congrFun (congrFun h0 (some x)) (some y)
  · intro e he
    obtain ⟨c, hc⟩ := hd.ray (fun x y => e (some x) (some y))
      ⟨fun x => he.self _, fun x y => he.symm _ _, fun x y z hh => he.tight _ _ _ hh⟩
    have h1 : ∀ j, e none (some j) = e none (some s) - c * d s j := by
      intro j
      have := he.tight none (some j) (some s) (by
        simp only [addAntipode, hm.self]; rw [hm.symm j s]; ring)
      rw [this, hc j s, hm.symm j s]
      ring
    have h2 := he.tight (some u) none (some v) (by simp only [addAntipode]; linarith)
    rw [he.symm (some u) none, h1 u, h1 v, hc u v] at h2
    have h3 : e none (some s) = c * h := by
      have : c * (d s u + d u v + d s v) = c * (2 * h) := by rw [hs]
      linarith
    refine ⟨c, ?_⟩
    rintro (_ | x) (_ | y) <;> simp only [addAntipode]
    · rw [he.self]; ring
    · rw [h1 y, h3]; ring
    · rw [he.symm, h1 x, h3]; ring
    · exact hc x y

/-! ### Cuts on at most four pairs of antipodes -/

/-- `±1` for a Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
theorem sg_abs (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- Patterns of four signs, the first one positive. -/
abbrev Pat := Bool × Bool × Bool

def Pat.at (z : Pat) : Fin 4 → ℝ
  | 0 => 1
  | 1 => sg z.1
  | 2 => sg z.2.1
  | 3 => sg z.2.2

theorem Pat.at_cases (z : Pat) (i : Fin 4) : z.at i = 1 ∨ z.at i = -1 := by
  fin_cases i <;> simp [Pat.at, sg_abs]

/-- **Four positions.** Correlations satisfying the triangle inequalities on four points are
a mixture of sign patterns. -/
theorem four_positions (r : Fin 4 → Fin 4 → ℝ) (h1 : ∀ i, r i i = 1) (hs : ∀ i j, r i j = r j i)
    (ht : ∀ i j k, r i j + r j k + r i k ≥ -1) (ht' : ∀ i j k, r i j - r j k - r i k ≥ -1) :
    ∃ p : Pat → ℝ, (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
      ∀ i j, ∑ z, p z * (z.at i * z.at j) = r i j := by
  -- the even patterns bound `t` below, the odd ones above
  let L (z : Pat) : ℝ := 1 + r 0 1 * sg z.1 + r 0 2 * sg z.2.1 + r 0 3 * sg z.2.2 +
    r 1 2 * (sg z.1 * sg z.2.1) + r 1 3 * (sg z.1 * sg z.2.2) + r 2 3 * (sg z.2.1 * sg z.2.2)
  obtain ⟨t, h⟩ : ∃ t : ℝ, ∀ z : Pat, 0 ≤ L z + t * (sg z.1 * sg z.2.1 * sg z.2.2) := by
    have a012 := ht 0 1 2
    have a013 := ht 0 1 3
    have a023 := ht 0 2 3
    have a123 := ht 1 2 3
    have b012 := ht' 0 1 2
    have b021 := ht' 0 2 1
    have b120 := ht' 1 2 0
    have b013 := ht' 0 1 3
    have b031 := ht' 0 3 1
    have b130 := ht' 1 3 0
    have b023 := ht' 0 2 3
    have b032 := ht' 0 3 2
    have b230 := ht' 2 3 0
    have b123 := ht' 1 2 3
    have b132 := ht' 1 3 2
    have b231 := ht' 2 3 1
    rw [hs 2 1] at b021
    rw [hs 2 0, hs 1 0] at b120
    rw [hs 3 1] at b031
    rw [hs 3 0, hs 1 0] at b130
    rw [hs 3 2] at b032
    rw [hs 3 0, hs 2 0] at b230
    rw [hs 3 2] at b132
    rw [hs 3 1, hs 2 1] at b231
    refine ⟨max (max (-L (true, true, true)) (-L (true, false, false)))
      (max (-L (false, true, false)) (-L (false, false, true))), ?_⟩
    set t := max (max (-L (true, true, true)) (-L (true, false, false)))
      (max (-L (false, true, false)) (-L (false, false, true))) with ht0
    have l1 : -L (true, true, true) ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have l2 : -L (true, false, false) ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    have l3 : -L (false, true, false) ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have l4 : -L (false, false, true) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have up : ∀ z : Pat, sg z.1 * sg z.2.1 * sg z.2.2 = -1 → t ≤ L z := by
      intro z hz
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      · obtain ⟨b1, b2, b3⟩ := z
        cases b1 <;> cases b2 <;> cases b3 <;> simp [sg, L] at hz ⊢ <;> linarith
    rintro ⟨b1, b2, b3⟩
    cases b1 <;> cases b2 <;> cases b3
    · have := up (false, false, false) (by simp [sg]); simp [sg] at this ⊢; linarith
    · simp [sg]; linarith
    · simp [sg]; linarith
    · have := up (false, true, true) (by simp [sg]); simp [sg] at this ⊢; linarith
    · simp [sg]; linarith
    · have := up (true, false, true) (by simp [sg]); simp [sg] at this ⊢; linarith
    · have := up (true, true, false) (by simp [sg]); simp [sg] at this ⊢; linarith
    · simp [sg]; linarith
  refine ⟨fun z => (L z + t * (sg z.1 * sg z.2.1 * sg z.2.2)) / 8,
    fun z => div_nonneg (h z) (by norm_num), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, L, sg]
    norm_num
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, L, sg, Pat.at, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, h1, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2] <;>
      norm_num <;> ring

/-- Four sites meeting every antipodal pair. -/
theorem exists_reps [Fintype V] [DecidableEq V] [Nonempty V] (hc : Fintype.card V ≤ 8) (σ : V → V)
    (h2 : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    ∃ ρ : Fin 4 → V, ∀ x, ∃ k, x = ρ k ∨ x = σ (ρ k) := by
  let G : Finset (Finset V) := univ.filter fun T => ∀ x ∈ T, σ x ∉ T
  obtain ⟨T, hT, hmax⟩ := G.exists_max_image card ⟨∅, by simp [G]⟩
  have hT : ∀ x ∈ T, σ x ∉ T := by simpa [G] using hT
  have hcov : ∀ x, x ∈ T ∨ σ x ∈ T := by
    intro x
    by_contra hn
    push_neg at hn
    have := hmax (insert x T) (by
      simp only [G, mem_filter, mem_univ, true_and, mem_insert]
      rintro y (rfl | hy) (h | h)
      · exact hne _ h
      · exact hn.2 h
      · exact hn.2 (by rw [← h, h2]; exact hy)
      · exact hT y hy h)
    rw [card_insert_of_notMem hn.1] at this
    omega
  have hinj : Function.Injective σ := fun a b h => by rw [← h2 a, h, h2]
  have hcard : T.card ≤ 4 := by
    have hd : Disjoint T (T.image σ) := by
      rw [disjoint_left]
      rintro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      exact hT y hy hx
    have := card_le_univ (T ∪ T.image σ)
    rw [card_union_of_disjoint hd, card_image_of_injective _ hinj] at this
    omega
  have hne' : T.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases hcov x with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → T, Function.Surjective f := by
    haveI : Nonempty T := hne'.to_subtype
    have : Fintype.card T ≤ Fintype.card (Fin 4) := by simpa using hcard
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le this
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩
  refine ⟨fun k => f k, fun x => ?_⟩
  rcases hcov x with h | h
  · obtain ⟨k, hk⟩ := hf ⟨x, h⟩
    exact ⟨k, Or.inl (by simp only [hk])⟩
  · obtain ⟨k, hk⟩ := hf ⟨σ x, h⟩
    exact ⟨k, Or.inr (by simp only [hk, h2])⟩

/-- On `3` to `8` sites a positive extreme semimetric has a site without an antipode. -/
theorem exists_unpaired [Fintype V] {d : V → V → ℝ} (hd : Extreme d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (h3 : 3 ≤ Fintype.card V) (h8 : Fintype.card V ≤ 8)
    {h : ℝ} (h0 : 0 < h) (hp : HalfPerimeter d h) : ∃ s, ∀ x, d s x ≠ h := by
  classical
  by_contra hn
  push_neg at hn
  have hm := hd.semi
  choose σ hσ using hn
  have hthird : ∀ x y, d (σ x) y = h - d x y := by
    intro x y
    have h1 := hp.le x (σ x) y
    have h2 := hm.tri x y (σ x)
    have h3 := hm.symm (σ x) y
    have h4 := hσ x
    linarith
  have hne : ∀ x, σ x ≠ x := by
    intro x hx
    have := hσ x
    rw [hx, hm.self] at this
    linarith
  have h2 : ∀ x, σ (σ x) = x := by
    intro x
    by_contra hx
    have := hpos _ _ hx
    rw [hthird, hthird, hm.self] at this
    linarith
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ρ, hρ⟩ := exists_reps h8 σ h2 hne
  -- each site is a signed representative
  have hrep : ∀ x, ∃ k : Fin 4, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (∀ y, 1 - 2 * d x y / h = e * (1 - 2 * d (ρ k) y / h)) := by
    intro x
    obtain ⟨k, rfl | rfl⟩ := hρ x
    · exact ⟨k, 1, Or.inl rfl, fun y => by ring⟩
    · refine ⟨k, -1, Or.inr rfl, fun y => ?_⟩
      rw [hthird]
      field_simp
      ring
  choose κ e he hκ using hrep
  let r : Fin 4 → Fin 4 → ℝ := fun i j => 1 - 2 * d (ρ i) (ρ j) / h
  have hr : ∀ x y, 1 - 2 * d x y / h = e x * e y * r (κ x) (κ y) := by
    intro x y
    rw [hκ x y, hm.symm (ρ (κ x)) y, hκ y (ρ (κ x)), hm.symm (ρ (κ y))]
    simp only [r]
    ring
  obtain ⟨p, hp0, hp1, hpr⟩ := four_positions r (fun i => by simp [r, hm.self])
    (fun i j => by simp only [r]; rw [hm.symm])
    (fun i j k => by
      have := hp.le (ρ i) (ρ j) (ρ k)
      have h5 : (d (ρ i) (ρ j) + d (ρ j) (ρ k) + d (ρ i) (ρ k)) / h ≤ 2 := by
        rw [div_le_iff₀ h0]; exact this
      simp only [r]
      have e : 1 - 2 * d (ρ i) (ρ j) / h + (1 - 2 * d (ρ j) (ρ k) / h) +
        (1 - 2 * d (ρ i) (ρ k) / h) = 3 - 2 * ((d (ρ i) (ρ j) + d (ρ j) (ρ k) + d (ρ i) (ρ k)) / h) := by
        ring
      rw [e]; linarith)
    (fun i j k => by
      have := hm.tri (ρ i) (ρ k) (ρ j)
      rw [hm.symm (ρ k) (ρ j)] at this
      have h5 : (d (ρ i) (ρ j) - d (ρ i) (ρ k) - d (ρ j) (ρ k)) / h ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
      simp only [r]
      have e : 1 - 2 * d (ρ i) (ρ j) / h - (1 - 2 * d (ρ j) (ρ k) / h) -
        (1 - 2 * d (ρ i) (ρ k) / h) =
          -1 - 2 * ((d (ρ i) (ρ j) - d (ρ i) (ρ k) - d (ρ j) (ρ k)) / h) := by ring
      rw [e]; linarith)
  -- the cut semimetric of a pattern
  let v : Pat → V → ℝ := fun z x => e x * z.at (κ x)
  have hv : ∀ z x, v z x = 1 ∨ v z x = -1 := by
    intro z x
    rcases he x with h | h <;> rcases z.at_cases (κ x) with h' | h' <;> simp [v, h, h']
  let c : Pat → V → V → ℝ := fun z x y => (1 - v z x * v z y) / 2
  have hdc : ∀ x y, d x y = h * ∑ z, p z * c z x y := by
    intro x y
    have h5 : ∑ z, p z * c z x y = (1 - e x * e y * r (κ x) (κ y)) / 2 := by
      rw [← hpr, mul_sum]
      have : ∀ z, p z * c z x y = p z / 2 - e x * e y * (p z * (z.at (κ x) * z.at (κ y))) / 2 :=
        fun z => by simp only [c, v]; ring
      rw [sum_congr rfl fun z _ => this z, sum_sub_distrib, ← sum_div, ← sum_div, hp1]
      ring
    rw [h5, ← hr]
    field_simp
    ring
  have hctri : ∀ z x y w, 0 ≤ c z x y + c z y w - c z x w := by
    intro z x y w
    simp only [c]
    rcases hv z x with h | h <;> rcases hv z y with h' | h' <;> rcases hv z w with h'' | h'' <;>
      rw [h, h', h''] <;> norm_num
  obtain ⟨z, hz⟩ : ∃ z, 0 < p z := by
    by_contra hn
    push_neg at hn
    have := sum_nonpos fun z (_ : z ∈ univ) => hn z
    linarith
  have hst : SameTight d (c z) := by
    refine ⟨fun x => ?_, fun x y => ?_, fun x y w hh => ?_⟩
    · simp only [c]; rcases hv z x with h | h <;> rw [h] <;> norm_num
    · simp only [c]; ring
    · have h6 : ∑ z, p z * (c z x y + c z y w - c z x w) = 0 := by
        have h7 : h * ∑ z, p z * (c z x y + c z y w - c z x w) = d x y + d y w - d x w := by
          rw [hdc x y, hdc y w, hdc x w, ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun z _ => by ring
        rw [hh] at h7
        have : h * ∑ z, p z * (c z x y + c z y w - c z x w) = 0 := by rw [h7]; ring
        exact (mul_eq_zero.1 this).resolve_left h0.ne'
      have h8 := (sum_eq_zero_iff_of_nonneg
        (fun z _ => mul_nonneg (hp0 z) (hctri z x y w))).1 h6 z (mem_univ z)
      have := (mul_eq_zero.1 h8).resolve_left hz.ne'
      linarith
  obtain ⟨a, ha⟩ := hd.ray _ hst
  -- two of three sites lie on the same side
  obtain ⟨x, y, hxy, hc0⟩ : ∃ x y, x ≠ y ∧ c z x y = 0 := by
    obtain ⟨x, y, w, hxy, hxw, hyw⟩ := Fintype.two_lt_card_iff.1 (by omega : 2 < Fintype.card V)
    rcases hv z x with h | h <;> rcases hv z y with h' | h' <;> rcases hv z w with h'' | h''
    · exact ⟨x, y, hxy, by simp only [c]; rw [h, h']; norm_num⟩
    · exact ⟨x, y, hxy, by simp only [c]; rw [h, h']; norm_num⟩
    · exact ⟨x, w, hxw, by simp only [c]; rw [h, h'']; norm_num⟩
    · exact ⟨y, w, hyw, by simp only [c]; rw [h', h'']; norm_num⟩
    · exact ⟨y, w, hyw, by simp only [c]; rw [h', h'']; norm_num⟩
    · exact ⟨x, w, hxw, by simp only [c]; rw [h, h'']; norm_num⟩
    · exact ⟨x, y, hxy, by simp only [c]; rw [h, h']; norm_num⟩
    · exact ⟨x, y, hxy, by simp only [c]; rw [h, h']; norm_num⟩
  have ha0 : a = 0 := by
    have := ha x y
    rw [hc0] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (hpos x y hxy).ne'
  -- but antipodes are separated
  have hx := hr x (σ x)
  have hcx : c z x (σ x) = 0 := by rw [ha, ha0, zero_mul]
  have hvx : v z x * v z (σ x) = 1 := by simp only [c] at hcx; linarith
  have hsep : ∀ w, c z x w = 0 := fun w => by rw [ha, ha0, zero_mul]
  -- every pattern of positive weight gives the zero semimetric, so `d` vanishes
  have hall : ∀ z', 0 < p z' → c z' x (σ x) = 1 := by
    intro z' hz'
    by_contra hne1
    have h9 : ∑ z, p z * (1 - c z x (σ x)) = 0 := by
      have h10 := hdc x (σ x)
      rw [hσ x] at h10
      have h11 : ∑ z, p z * c z x (σ x) = 1 := by
        have : h * (∑ z, p z * c z x (σ x) - 1) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left h0.ne'
        linarith
      simp only [mul_sub, mul_one, sum_sub_distrib, hp1, h11, sub_self]
    have h12 := (sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg (hp0 z) (by
      simp only [c]
      rcases hv z x with h | h <;> rcases hv z (σ x) with h' | h' <;> rw [h, h'] <;> norm_num
      ))).1 h9 z' (mem_univ z')
    have := (mul_eq_zero.1 h12).resolve_left hz'.ne'
    exact hne1 (by linarith)
  have := hall z hz
  rw [hcx] at this
  exact zero_ne_one this

/-- One more site. -/
theorem extend_one [Fintype V] {d : V → V → ℝ} (hd : Extreme d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (h3 : 3 ≤ Fintype.card V) (h8 : Fintype.card V ≤ 8) :
    ∃ d' : Option V → Option V → ℝ, Extreme d' ∧ (∀ x y, x ≠ y → 0 < d' x y) ∧
      ∀ x y, d' (some x) (some y) = d x y := by
  have hm := hd.semi
  obtain ⟨h, h0, hp⟩ := exists_halfPerimeter hm hpos h3
  obtain ⟨s, hs⟩ := exists_unpaired hd hpos h3 h8 h0 hp
  -- a tight perimeter through an unpaired site
  obtain ⟨s, u, v, hs, hsuv⟩ : ∃ s u v, (∀ x, d s x ≠ h) ∧ d s u + d u v + d s v = 2 * h := by
    by_cases ha : ∃ u v, d u v = h
    · obtain ⟨u, v, huv⟩ := ha
      refine ⟨s, u, v, hs, ?_⟩
      have h1 := hp.le s u v
      have h2 := hm.tri u s v
      have h3 := hm.symm u s
      linarith
    · push_neg at ha
      obtain ⟨x, y, z, -, -, -, hh⟩ := hp.eq
      exact ⟨x, y, z, ha x, hh⟩
  refine ⟨addAntipode d h s, addAntipode_extreme hd hp hsuv, ?_, fun x y => rfl⟩
  rintro (_ | x) (_ | y) hne <;> simp only [addAntipode]
  · exact absurd rfl hne
  · exact sub_pos.2 (lt_of_le_of_ne (hp.dist_le hm s y) (hs y))
  · exact sub_pos.2 (lt_of_le_of_ne (hp.dist_le hm s x) (hs x))
  · exact hpos x y (fun h => hne (by rw [h]))

/-- **Extension** to nine sites. -/
theorem extend_to_nine (n : ℕ) : ∀ (V : Type) [Fintype V] (d : V → V → ℝ), Extreme d →
    (∀ x y, x ≠ y → 0 < d x y) → 3 ≤ Fintype.card V → Fintype.card V + n = 9 →
    ∃ (D : Fin 9 → Fin 9 → ℝ) (ι : V → Fin 9), Extreme D ∧ (∀ x y, x ≠ y → 0 < D x y) ∧
      ∀ x y, d x y = D (ι x) (ι y) := by
  induction n with
  | zero =>
    intro V _ d hd hpos _ hc
    let f : V ≃ Fin 9 := Fintype.equivFinOfCardEq (by omega)
    refine ⟨fun x y => d (f.symm x) (f.symm y), f, hd.comp_equiv f.symm, ?_, by simp⟩
    exact fun x y hne => hpos _ _ (fun h => hne (f.symm.injective h))
  | succ n ih =>
    intro V _ d hd hpos h3 hc
    obtain ⟨d', h1, h2, h4⟩ := extend_one hd hpos h3 (by omega)
    obtain ⟨D, ι, a, b, c⟩ := ih (Option V) d' h1 h2 (by simp; omega) (by simp; omega)
    exact ⟨D, fun x => ι (some x), a, b, fun x y => by rw [← h4, c]⟩

end NineSites
