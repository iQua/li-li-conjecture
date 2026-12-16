import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! Finite routing feasibility proved from compact convex separation, rather
than postulated as an LP duality assumption. -/
namespace FractionalRouting
open Finset Set
variable {E R : Type} [Fintype E] [Fintype R] [DecidableEq E]

/-- Coefficients of a real linear functional in the physical-edge basis. -/
theorem functional_eq_sum (f : (E → ℝ) →L[ℝ] ℝ) (x : E → ℝ) :
    f x = ∑ a, x a * f (Pi.single a 1) := by
  classical
  rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hs : (Pi.single a (x a) : E → ℝ) = x a • (Pi.single a (1 : ℝ) : E → ℝ) := by
    ext b
    simp [Pi.single_apply]
  rw [hs, map_smul]
  simp [smul_eq_mul]

omit [Fintype E] in
/-- Boundedness above on the full downward capacity orthant forces every
physical-edge coefficient of the separating functional to be nonnegative. -/
theorem nonneg_coeff_of_bounded_Iic (f : (E → ℝ) →L[ℝ] ℝ) (cap : E → ℝ)
    (u : ℝ) (h : ∀ x ∈ Set.Iic cap, f x < u) (a : E) :
    0 ≤ f (Pi.single a 1) := by
  classical
  have hcap : f cap < u := h cap (Set.mem_Iic.mpr le_rfl)
  by_contra hn
  have hn : f (Pi.single a 1) < 0 := lt_of_not_ge hn
  let m := (u-f cap+1)/(-f (Pi.single a 1))
  have hm : 0 ≤ m := le_of_lt (div_pos (by linarith) (by linarith))
  have hx : cap - m • (Pi.single a (1 : ℝ) : E → ℝ) ∈ Set.Iic cap := by
    intro b
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_le_self _ (mul_nonneg hm (by simp only [Pi.single_apply]; split_ifs <;> norm_num))
  have hh := h _ hx
  rw [map_sub,map_smul] at hh
  change f cap - m * f (Pi.single a 1) < u at hh
  have hm' : m * (-f (Pi.single a 1))=u-f cap+1 :=
    div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hn))
  nlinarith

/-- The finite routing alternative: all nonnegative price inequalities imply
a point of the convex hull of actual route loads below the same capacity. -/
theorem exists_convex_load_le (load : R → E → ℝ) (cap : E → ℝ)
    (h : ∀ w : E → ℝ, (∀ a, 0 ≤ w a) →
      ∃ r, ∑ a, w a * load r a ≤ ∑ a, w a * cap a) :
    ∃ x ∈ convexHull ℝ (Set.range load), x ≤ cap := by
  classical
  by_contra hn
  have hd : Disjoint (Set.Iic cap) (convexHull ℝ (Set.range load)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hn ⟨x,hx',hx⟩
  obtain ⟨f,u,v,hleft,huv,hright⟩ := _root_.geometric_hahn_banach_closed_compact
    (convex_Iic cap) isClosed_Iic (convex_convexHull ℝ _)
    ((Set.finite_range load).isCompact_convexHull (𝕜 := ℝ)) hd
  have hw := nonneg_coeff_of_bounded_Iic f cap u hleft
  obtain ⟨r,hr⟩ := h (fun a => f (Pi.single a 1)) hw
  have hl : f cap < u := hleft cap (Set.mem_Iic.mpr le_rfl)
  have hh : v < f (load r) := hright _ (subset_convexHull ℝ _ (Set.mem_range_self r))
  rw [functional_eq_sum f cap] at hl
  rw [functional_eq_sum f (load r)] at hh
  simp only [mul_comm] at hr
  linarith

/-- Explicit finitely supported fractional routing: a finite probability
mixture of route assignments, with coordinatewise expected load bounds. -/
theorem exists_fractional_mixture (load : R → E → ℝ) (cap : E → ℝ)
    (h : ∀ w : E → ℝ, (∀ a, 0 ≤ w a) →
      ∃ r, ∑ a, w a * load r a ≤ ∑ a, w a * cap a) :
    ∃ (B : Type) (_ : Fintype B) (weight : B → ℝ) (route : B → R),
      (∀ b, 0 ≤ weight b) ∧ ∑ b, weight b=1 ∧
      ∀ a, ∑ b, weight b * load (route b) a ≤ cap a := by
  obtain ⟨x,hx,hcap⟩ := exists_convex_load_le load cap h
  obtain ⟨B,hB,weight,z,hw,hs,hz,heq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose route hr using hz
  refine ⟨B,hB,weight,route,hw,hs,?_⟩
  intro a
  have heqa := congrFun heq a
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hr] using heqa.le.trans (hcap a)

end FractionalRouting

#print axioms FractionalRouting.exists_fractional_mixture
