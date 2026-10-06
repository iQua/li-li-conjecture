import Generalizations.BGS.PermutationCoverBounds
import Generalizations.BGS.CycleSwitch

/-! Exact physical-edge semantics of the color-preserving permutation switch. -/

namespace LiLi.Generalizations.BGS

open SimpleGraph

variable {d k q : ℕ} (π : CoverPermutations d k q)

abbrev coverLeft (b : Fin k) (x : Fin q) : (Fin k × Fin q) ⊕ (Fin d × Fin q) :=
  Sum.inl (b,x)
abbrev coverRight (a : Fin d) (y : Fin q) : (Fin k × Fin q) ⊕ (Fin d × Fin q) :=
  Sum.inr (a,y)

theorem switch_new_left (b : Fin k) (a : Fin d) (x y : Fin q) :
    (permutationGraph (switchMatching π b a x y)).Adj
      (coverLeft b x) (coverRight a (π b a y)) := by
  exact switchMatching_x π b a x y

theorem switch_new_right (b : Fin k) (a : Fin d) (x y : Fin q) :
    (permutationGraph (switchMatching π b a x y)).Adj
      (coverLeft b y) (coverRight a (π b a x)) := by
  exact switchMatching_y π b a x y

theorem switch_deletes_old_left (b : Fin k) (a : Fin d) (x y : Fin q) (hxy : x ≠ y) :
    ¬ (permutationGraph (switchMatching π b a x y)).Adj
      (coverLeft b x) (coverRight a (π b a x)) := by
  intro h
  change switchMatching π b a x y b a x = π b a x at h
  rw [switchMatching_x] at h
  exact hxy ((π b a).injective h).symm

/-- Away from the two new edges, every switched edge is an old edge and
neither of the two deleted matching edges. -/
theorem switch_retains_old (b : Fin k) (a : Fin d) (x y : Fin q)
    (e : Sym2 ((Fin k × Fin q) ⊕ (Fin d × Fin q)))
    (he : e ∈ (permutationGraph (switchMatching π b a x y)).edgeSet)
    (hn₁ : e ≠ s(coverLeft b x,coverRight a (π b a y)))
    (hn₂ : e ≠ s(coverLeft b y,coverRight a (π b a x))) :
    e ∈ (permutationGraph π).edgeSet ∧
      e ≠ s(coverLeft b x,coverRight a (π b a x)) ∧
      e ≠ s(coverLeft b y,coverRight a (π b a y)) := by
  induction e using Sym2.inductionOn with
  | hf z w =>
    rcases z with ⟨j,z⟩ | ⟨c,z⟩ <;> rcases w with ⟨j',w⟩ | ⟨c',w⟩
    · simp [permutationGraph] at he
    · by_cases hj : j = b <;> by_cases hc : c' = a <;>
        by_cases hz : z = x <;> by_cases hy : z = y <;>
        simp_all [permutationGraph,switchMatching,coverLeft,coverRight,
          Equiv.Perm.mul_apply,Equiv.swap_apply_def,Sym2.eq,Sym2.rel_iff',Prod.mk.injEq]
    · by_cases hj : j' = b <;> by_cases hc : c = a <;>
        by_cases hw : w = x <;> by_cases hy : w = y <;>
        simp_all [permutationGraph,switchMatching,coverLeft,coverRight,
          Equiv.Perm.mul_apply,Equiv.swap_apply_def,Sym2.eq,Sym2.rel_iff',Prod.mk.injEq]
    · simp [permutationGraph] at he

/-- Any actual cover cycle contains an edge of one specified color pair. -/
theorem cycle_contains_matching_edge {w}
    (p : (permutationGraph π).Walk w w) (hp : p.IsCycle) :
    ∃ (b : Fin k) (a : Fin d) (x : Fin q),
      s(coverLeft b x,coverRight a (π b a x)) ∈ p.edges := by
  cases p with
  | nil => exact (SimpleGraph.Walk.not_isCycle_nil hp).elim
  | @cons w z _ h p =>
    rcases w with ⟨b,x⟩ | ⟨a,y⟩ <;> rcases z with ⟨b',x'⟩ | ⟨a',y'⟩
    · simp [permutationGraph] at h
    · change π b a' x = y' at h
      refine ⟨b,a',x,?_⟩
      change s(Sum.inl (b,x),Sum.inr (a',π b a' x)) ∈
        s(Sum.inl (b,x),Sum.inr (a',y')) :: p.edges
      apply List.mem_cons.mpr
      left
      rw [h]
    · change π b' a x' = y at h
      refine ⟨b',a,x',?_⟩
      change s(Sum.inl (b',x'),Sum.inr (a,π b' a x')) ∈
        s(Sum.inr (a,y),Sum.inl (b',x')) :: p.edges
      apply List.mem_cons.mpr
      left
      rw [h]
      exact Sym2.eq_swap
    · simp [permutationGraph] at h

#print axioms switch_retains_old
#print axioms cycle_contains_matching_edge

end LiLi.Generalizations.BGS
