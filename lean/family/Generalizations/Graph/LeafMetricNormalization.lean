import Generalizations.Graph.PositiveMetric

/-! Padding source-leaf edges turns heterogeneous integral distance bounds into a common bound.
The padding budget is exact even if the supplied leaf-edge function is not injective. -/
namespace LiLi.Generalizations.Graph.LeafMetricNormalization
open LiLi.RoutingMetric
open scoped BigOperators
variable {V E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
variable (tail head : E → V) (source sink : I → V) (leaf : I → E)

theorem source_leaf_used
    (hl : ∀ i e, tail e = source i ∨ head e = source i → e = leaf i)
    (hst : ∀ i, source i ≠ sink i)
    (i : I) (p : UWalk tail head (source i) (sink i)) : 1 ≤ p.edgeUsage (leaf i) := by
  generalize hs : source i = s at p
  generalize ht : sink i = t at p
  cases p with
  | nil v => exact False.elim (hst i (hs.trans ht.symm))
  | forward e p =>
    have he : e = leaf i := hl i e (Or.inl hs.symm)
    subst e
    simp [UWalk.edgeUsage,UWalk.marks]
  | backward e p =>
    have he : e = leaf i := hl i e (Or.inr hs.symm)
    subst e
    simp [UWalk.edgeUsage,UWalk.marks]

def padding (h : I → ℤ) (b : ℤ) (e : E) : ℤ :=
  ∑ i, if e = leaf i then b-h i else 0

def padded (ell : E → ℤ) (h : I → ℤ) (b : ℤ) (e : E) : ℤ :=
  ell e + padding leaf h b e

theorem padding_nonneg (h : I → ℤ) (b : ℤ) (hb : ∀ i, h i ≤ b) (e : E) :
    0 ≤ padding leaf h b e := by
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> have := hb i <;> omega

theorem padded_positive (ell : E → ℤ) (h : I → ℤ) (b : ℤ)
    (hell : ∀ e, 0 < ell e) (hb : ∀ i, h i ≤ b) (e : E) :
    0 < padded leaf ell h b e := by
  have := padding_nonneg leaf h b hb e
  have := hell e
  unfold padded
  omega

theorem padded_budget (ell : E → ℤ) (h : I → ℤ) (b : ℤ) :
    (∑ e, padded leaf ell h b e) = (∑ e, ell e) + Fintype.card I*b - ∑ i, h i := by
  simp only [padded, padding, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]
  ring

theorem padded_budget_lt (ell : E → ℤ) (h : I → ℤ) (b : ℤ)
    (hgap : (∑ e, ell e) < ∑ i, h i) :
    (∑ e, padded leaf ell h b e) < Fintype.card I*b := by
  rw [padded_budget]
  omega

theorem padded_walk_length (ell : E → ℤ) (h : I → ℤ) (b : ℤ)
    {u v : V} (p : UWalk tail head u v) :
    p.length (padded leaf ell h b) = p.length ell +
      ∑ i, (b-h i)*(p.edgeUsage (leaf i) : ℤ) := by
  rw [UWalk.length_eq_usage, UWalk.length_eq_usage]
  simp only [padded, padding, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [ite_mul]

theorem padded_distance (ell : E → ℤ) (h : I → ℤ) (b : ℤ)
    (hb : ∀ i, h i ≤ b)
    (hl : ∀ i e, tail e = source i ∨ head e = source i → e = leaf i)
    (hst : ∀ i, source i ≠ sink i)
    (hd : ∀ i, ∀ p : UWalk tail head (source i) (sink i), h i ≤ p.length ell)
    (i : I) (p : UWalk tail head (source i) (sink i)) :
    b ≤ p.length (padded leaf ell h b) := by
  rw [padded_walk_length]
  have hu : (1 : ℤ) ≤ p.edgeUsage (leaf i) := by
    exact_mod_cast source_leaf_used tail head source sink leaf hl hst i p
  have hn : 0 ≤ b-h i := sub_nonneg.mpr (hb i)
  have hm := mul_le_mul_of_nonneg_left hu hn
  have hs : (b-h i)*(p.edgeUsage (leaf i) : ℤ) ≤
      ∑ j, (b-h j)*(p.edgeUsage (leaf j) : ℤ) := by
    apply Finset.single_le_sum (s := Finset.univ)
      (f := fun j => (b-h j)*(p.edgeUsage (leaf j) : ℤ))
    · intro j hj
      exact mul_nonneg (sub_nonneg.mpr (hb j)) (Nat.cast_nonneg _)
    · simp
  have hp := hd i p
  linarith

#print axioms padded_budget_lt
#print axioms padded_distance
end LiLi.Generalizations.Graph.LeafMetricNormalization
