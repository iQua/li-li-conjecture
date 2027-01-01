import NineSites.Reduce
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

/-!
# Extreme semimetrics

`Extreme d` says that the triangle equalities satisfied by the nonzero semimetric `d` determine
it up to a factor. This is extremality of its ray in the cone of semimetrics. The price
inequality for all semimetrics follows from the extreme ones by the Krein–Milman theorem.
-/
namespace NineSites
open Finset

variable {V : Type}

/-- `e` satisfies every triangle equality that `d` satisfies. -/
structure SameTight (d e : V → V → ℝ) : Prop where
  self : ∀ x, e x x = 0
  symm : ∀ x y, e x y = e y x
  tight : ∀ x y z, d x z = d x y + d y z → e x z = e x y + e y z

structure Extreme (d : V → V → ℝ) : Prop where
  semi : Semimetric d
  ne : d ≠ 0
  ray : ∀ e, SameTight d e → ∃ c : ℝ, ∀ x y, e x y = c * d x y

/-- Semimetrics of total length one. -/
def base (V : Type) [Fintype V] : Set (V → V → ℝ) :=
  {d | Semimetric d ∧ ∑ x, ∑ y, d x y = 1}

section
variable [Fintype V]

theorem base_convex : Convex ℝ (base V) := by
  rintro d ⟨hd, hd1⟩ e ⟨he, he1⟩ a b ha hb hab
  refine ⟨⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩, ?_⟩
  · simp [hd.self, he.self]
  · simp [hd.symm x y, he.symm x y]
  · have h1 := mul_le_mul_of_nonneg_left (hd.tri x y z) ha
    have h2 := mul_le_mul_of_nonneg_left (he.tri x y z) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [hd1, he1]
    linarith

theorem base_compact : IsCompact (base V) := by
  have hc : IsClosed (base V) := by
    have e : base V = (⋂ x, {d | d x x = 0}) ∩ (⋂ x, ⋂ y, {d | d x y = d y x}) ∩
        (⋂ x, ⋂ y, ⋂ z, {d | d x z ≤ d x y + d y z}) ∩ {d | ∑ x, ∑ y, d x y = 1} := by
      ext d
      simp only [base, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨⟨h.1.self, h.1.symm⟩, h.1.tri⟩, h.2⟩,
        fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩⟩
    rw [e]
    refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (0 : V → V → ℝ)) (b := fun _ _ => 1)).of_isClosed_subset hc ?_
  rintro d ⟨hd, h1⟩
  refine ⟨fun x y => hd.nonneg x y, fun x y => ?_⟩
  rw [← h1]
  exact (single_le_sum (f := fun y => d x y) (fun y _ => hd.nonneg x y) (mem_univ y)).trans
    (single_le_sum (f := fun x => ∑ y, d x y)
      (fun x _ => sum_nonneg fun y _ => hd.nonneg x y) (mem_univ x))

/-- Extreme points of the base are extreme semimetrics. -/
theorem extreme_of_mem {d : V → V → ℝ} (h : d ∈ (base V).extremePoints ℝ) : Extreme d := by
  obtain ⟨⟨hd, h1⟩, hext⟩ := mem_extremePoints.1 h
  refine ⟨hd, ?_, ?_⟩
  · rintro rfl
    simp at h1
  intro e he
  set c := ∑ x, ∑ y, e x y with hc
  -- a perturbation direction of total length zero
  let g : V → V → ℝ := fun x y => e x y - c * d x y
  have hg0 : ∑ x, ∑ y, g x y = 0 := by
    simp only [g, sum_sub_distrib, ← mul_sum, h1, mul_one, ← hc, sub_self]
  have hgt : ∀ x y z, d x z = d x y + d y z → g x z = g x y + g y z := fun x y z hh => by
    simp only [g, he.tight x y z hh, hh]; ring
  obtain ⟨ε, hε, hsl⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x y z,
      ε * |g x y + g y z - g x z| ≤ d x y + d y z - d x z := by
    have : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ q : V × V × V,
        ε * |g q.1 q.2.1 + g q.2.1 q.2.2 - g q.1 q.2.2| ≤
          d q.1 q.2.1 + d q.2.1 q.2.2 - d q.1 q.2.2 := by
      rw [Filter.eventually_all]
      rintro ⟨x, y, z⟩
      rcases (sub_nonneg.2 (hd.tri x y z)).eq_or_lt with h0 | hlt
      · refine Filter.Eventually.of_forall fun ε => ?_
        have := hgt x y z (by linarith)
        simp only
        rw [← h0, this]
        simp
      · have ht : Filter.Tendsto (fun ε : ℝ => ε * |g x y + g y z - g x z|)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have : Filter.Tendsto (fun ε : ℝ => ε * |g x y + g y z - g x z|) (nhds 0)
              (nhds (0 * |g x y + g y z - g x z|)) :=
            (continuous_id.mul continuous_const).tendsto 0
          rw [zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact (ht.eventually (gt_mem_nhds hlt)).mono fun ε h => h.le
    obtain ⟨ε, h2, h3⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, fun x y z => h2 (x, y, z)⟩
  have hmem : ∀ s : ℝ, |s| = ε → (fun x y => d x y + s * g x y) ∈ base V := by
    intro s hs
    refine ⟨⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩, ?_⟩
    · simp [g, hd.self, he.self]
    · simp only [g, hd.symm x y, he.symm x y]
    · have h2 := hsl x y z
      have h3 : -(s * (g x y + g y z - g x z)) ≤ ε * |g x y + g y z - g x z| := by
        rw [← hs, ← abs_mul]
        exact neg_le_abs _
      nlinarith
    · simp only [sum_add_distrib, ← mul_sum, h1, hg0, mul_zero, add_zero]
  have hp := hext _ (hmem ε (abs_of_pos hε)) _ (hmem (-ε) (by rw [abs_neg, abs_of_pos hε]))
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      ext x y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩
  refine ⟨c, fun x y => ?_⟩
  have h4 : d x y + ε * g x y = d x y := congrFun (congrFun hp.1 x) y
  have h5 : ε * g x y = 0 := by linarith
  have h6 : g x y = 0 := (mul_eq_zero.1 h5).resolve_left hε.ne'
  simp only [g] at h6
  linarith

/-- **Conic generation.** A price inequality that holds for the extreme semimetrics holds for
all semimetrics. -/
theorem priceIneq_of_extreme [DecidableEq V] {I τ : Type} [Fintype I] [Fintype τ]
    [LinearOrder τ] (P : Protocol V I τ) (H : ∀ d, Extreme d → P.PriceIneq d) (d : V → V → ℝ)
    (hd : Semimetric d) : P.PriceIneq d := by
  let φ : (V → V → ℝ) → ℝ := fun e =>
    ∑ i, e (P.src i) (P.dst i) * P.rate i - ∑ t, e (P.tail t) (P.head t) * P.cost t
  have hφ : IsLinearMap ℝ φ := by
    constructor
    · intro x y
      simp only [φ, Pi.add_apply, add_mul, sum_add_distrib]
      ring
    · intro c x
      simp only [φ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_sub]
  have hcl : IsClosed {e | φ e ≤ 0} := isClosed_le (by fun_prop) continuous_const
  have hsub : base V ⊆ {e | φ e ≤ 0} := by
    rw [← closure_convexHull_extremePoints base_compact base_convex]
    refine closure_minimal (convexHull_min (fun e he => ?_) (convex_halfSpace_le hφ 0)) hcl
    exact sub_nonpos.2 (H e (extreme_of_mem he))
  by_cases h0 : ∑ x, ∑ y, d x y = 0
  · have hz : ∀ x y, d x y = 0 := by
      intro x y
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun x _ => sum_nonneg fun y _ => hd.nonneg x y)).1 h0 x (mem_univ x)
      exact (sum_eq_zero_iff_of_nonneg (fun y _ => hd.nonneg x y)).1 h1 y (mem_univ y)
    simp [Protocol.PriceIneq, hz]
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
    have h3 : φ d ≤ 0 := by
      by_contra hn
      push_neg at hn
      exact absurd h2 (not_le.2 (mul_pos (inv_pos.2 hpos) hn))
    exact sub_nonpos.1 h3

end

/-- Extremality passes to the quotient by zero distances, and back along surjections. -/
theorem Extreme.of_comp {W : Type} {d : W → W → ℝ} (π : V → W) (hπ : Function.Surjective π)
    (h : Extreme fun x y => d (π x) (π y)) : Extreme d := by
  refine ⟨⟨hπ.forall.2 h.semi.self, hπ.forall₂.2 h.semi.symm, hπ.forall₃.2 h.semi.tri⟩, ?_, ?_⟩
  · rintro rfl
    exact h.ne rfl
  · intro e he
    obtain ⟨c, hc⟩ := h.ray (fun x y => e (π x) (π y))
      ⟨fun x => he.self _, fun x y => he.symm _ _, fun x y z hh => he.tight _ _ _ hh⟩
    exact ⟨c, hπ.forall₂.2 hc⟩

theorem Extreme.comp_equiv {W : Type} {d : W → W → ℝ} (h : Extreme d) (e : V ≃ W) :
    Extreme fun x y => d (e x) (e y) := by
  refine Extreme.of_comp e.symm e.symm.surjective ?_
  simpa using h

/-- Merging the classes at distance zero. -/
theorem exists_quotient {d : V → V → ℝ} (h : Extreme d) :
    ∃ (W : Type) (π : V → W) (d' : W → W → ℝ), Function.Surjective π ∧ Extreme d' ∧
      (∀ x y, x ≠ y → 0 < d' x y) ∧ ∀ x y, d x y = d' (π x) (π y) := by
  have hd := h.semi
  let r : Setoid V := ⟨fun x y => d x y = 0, hd.self, fun {x y} hh => by rw [hd.symm]; exact hh,
    fun {x y z} h1 h2 => le_antisymm (by have := hd.tri x y z; linarith) (hd.nonneg _ _)⟩
  have hw : ∀ a b a' b' : V, r a a' → r b b' → d a b = d a' b' := by
    intro a b a' b' h1 h2
    have h1 : d a a' = 0 := h1
    have h2 : d b b' = 0 := h2
    have t1 := hd.tri a a' b
    have t2 := hd.tri a' b' b
    have t3 := hd.tri a' a b'
    have t4 := hd.tri a b b'
    rw [hd.symm b' b] at t2
    rw [hd.symm a' a] at t3
    linarith
  let d' : Quotient r → Quotient r → ℝ := Quotient.lift₂ d hw
  refine ⟨Quotient r, Quotient.mk r, d', Quotient.mk_surjective,
    Extreme.of_comp (Quotient.mk r) Quotient.mk_surjective h, ?_, fun _ _ => rfl⟩
  intro x y
  induction x using Quotient.ind
  induction y using Quotient.ind
  rename_i a b
  intro hne
  exact lt_of_le_of_ne (hd.nonneg a b) fun hh => hne (Quotient.sound hh.symm)

end NineSites
