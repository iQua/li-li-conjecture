import RoutingMetric

/-!
# A strictly positive integer metric without changing the graph

For an integer certificate with H>Q, multiply every old length and demand
bound by |E|+1, then add one to every edge length. The total added cost is
|E|, strictly less than the amplified integer surplus. No contraction or
rational denominator argument is needed.
-/

namespace LiLi.Generalizations.Graph.PositiveMetric

open LiLi.RoutingMetric
open scoped BigOperators

variable {V E I : Type*} [Fintype E] [Fintype I]

def factor (_E : Type*) [Fintype _E] : ℤ := Fintype.card _E + 1

def repair (ell : E → ℤ) (e : E) : ℤ := factor E * ell e + 1

theorem factor_pos : 0 < factor E := by
  unfold factor
  have := Nat.cast_nonneg (α := ℤ) (Fintype.card E)
  omega

theorem repaired_positive (ell : E → ℤ) (hell : ∀ e, 0 ≤ ell e) (e : E) :
    0 < repair ell e := by
  have hs := factor_pos (E := E)
  have he := mul_nonneg (le_of_lt hs) (hell e)
  unfold repair
  omega

theorem repaired_budget (ell : E → ℤ) :
    (∑ e, repair ell e) = factor E * (∑ e, ell e) + Fintype.card E := by
  simp [repair, Finset.sum_add_distrib, Finset.mul_sum]

theorem strict_budget (ell : E → ℤ) (h : I → ℤ)
    (hgap : (∑ e, ell e) < ∑ i, h i) :
    (∑ e, repair ell e) < ∑ i, factor E * h i := by
  rw [repaired_budget, ← Finset.mul_sum]
  have hs := factor_pos (E := E)
  have hdiff : (∑ e, ell e) + 1 ≤ ∑ i, h i := by omega
  have hm := mul_le_mul_of_nonneg_left hdiff (le_of_lt hs)
  calc
    factor E * (∑ e, ell e) + Fintype.card E <
        factor E * (∑ e, ell e) + factor E := by unfold factor; omega
    _ = factor E * ((∑ e, ell e) + 1) := by ring
    _ ≤ factor E * ∑ i, h i := hm

theorem walk_length_lower (tail head : E → V) (ell : E → ℤ)
    {u v : V} (p : UWalk tail head u v) :
    factor E * p.length ell ≤ p.length (repair ell) := by
  induction p with
  | nil => simp [UWalk.length]
  | forward e p ih =>
    simp only [UWalk.length, repair]
    rw [mul_add]
    omega
  | backward e p ih =>
    simp only [UWalk.length, repair]
    rw [mul_add]
    omega

omit [Fintype I] in
/-- The inherited lower bounds apply to all undirected walks, with multiplicity. -/
theorem distance_lower (tail head : E → V) (ell : E → ℤ)
    (source sink : I → V) (h : I → ℤ)
    (hpaths : ∀ i, ∀ p : UWalk tail head (source i) (sink i), h i ≤ p.length ell)
    (i : I) (p : UWalk tail head (source i) (sink i)) :
    factor E * h i ≤ p.length (repair ell) := by
  exact (mul_le_mul_of_nonneg_left (hpaths i p) (le_of_lt factor_pos)).trans
    (walk_length_lower tail head ell p)

#print axioms strict_budget
#print axioms distance_lower

end LiLi.Generalizations.Graph.PositiveMetric
