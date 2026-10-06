import Generalizations.BGS.NeighborhoodBound

/-! Concrete degree and radius bounds for the finite permutation-cover space. -/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

variable {d k q : ℕ} (π : CoverPermutations d k q)

theorem permutationCover_edge_apply (hd : 0 < d) (hk : 0 < k) (hq : 0 < q)
    (b : Fin k) (x : Fin q) (a : Fin d) :
    (permutationCover d k q hd hk hq π).edgeEquiv (finProdFinEquiv (b,x),a) =
      (finProdFinEquiv (a,π b a x),b) := by
  change (finProdFinEquiv (a,π (finProdFinEquiv.symm (finProdFinEquiv (b,x))).1 a
    (finProdFinEquiv.symm (finProdFinEquiv (b,x))).2),
    (finProdFinEquiv.symm (finProdFinEquiv (b,x))).1) = _
  simp only [Equiv.symm_apply_apply]

def permutationCoverIso (hd : 0 < d) (hk : 0 < k) (hq : 0 < q) :
    permutationGraph π ≃g (permutationCover d k q hd hk hq π).graph where
  toEquiv := Equiv.sumCongr finProdFinEquiv finProdFinEquiv
  map_rel_iff' := by
    rintro (⟨b,x⟩ | ⟨a,y⟩) (⟨c,z⟩ | ⟨c,z⟩)
    · rfl
    · change (∃ a, ((permutationCover d k q hd hk hq π).edgeEquiv
        (finProdFinEquiv (b,x),a)).1 = finProdFinEquiv (c,z)) ↔ π b c x = z
      simp only [permutationCover_edge_apply]
      constructor
      · rintro ⟨a,ha⟩
        have hh := finProdFinEquiv.injective ha
        obtain ⟨rfl,hval⟩ := Prod.mk.inj hh
        exact hval
      · intro h
        exact ⟨c,by rw [h]⟩
    · change (∃ c', ((permutationCover d k q hd hk hq π).edgeEquiv
        (finProdFinEquiv (c,z),c')).1 = finProdFinEquiv (a,y)) ↔ π c a z = y
      simp only [permutationCover_edge_apply]
      constructor
      · rintro ⟨c',hc⟩
        have hh := finProdFinEquiv.injective hc
        obtain ⟨rfl,hval⟩ := Prod.mk.inj hh
        exact hval
      · intro h
        exact ⟨a,by rw [h]⟩
    · rfl

theorem permutationGraph_left_neighbors (b : Fin k) (x : Fin q) :
    neighbors (permutationGraph π) (Sum.inl (b,x)) =
      Finset.univ.image (fun a : Fin d => Sum.inr (a,π b a x)) := by
  classical
  ext v
  rcases v with ⟨j,z⟩ | ⟨a,y⟩
  · simp [permutationGraph]
  · simp [permutationGraph,Prod.mk.injEq]

theorem permutationGraph_right_neighbors (a : Fin d) (y : Fin q) :
    neighbors (permutationGraph π) (Sum.inr (a,y)) =
      Finset.univ.image (fun b : Fin k => Sum.inl (b,(π b a).symm y)) := by
  classical
  ext v
  rcases v with ⟨b,x⟩ | ⟨j,z⟩
  · simp only [mem_neighbors,permutationGraph,Finset.mem_image,Finset.mem_univ,
      true_and,Sum.inl.injEq,Prod.mk.injEq,exists_eq_left]
    constructor
    · intro h; simpa using (congrArg (π b a).symm h).symm
    · intro h; simpa using (congrArg (π b a) h).symm
  · simp [permutationGraph]

theorem permutationGraph_degree_bound (v : (Fin k × Fin q) ⊕ (Fin d × Fin q)) :
    (neighbors (permutationGraph π) v).card ≤ max d k := by
  classical
  rcases v with ⟨b,x⟩ | ⟨a,y⟩
  · rw [permutationGraph_left_neighbors]
    exact (Finset.card_image_le.trans (by simp)).trans (le_max_left d k)
  · rw [permutationGraph_right_neighbors]
    exact (Finset.card_image_le.trans (by simp)).trans (le_max_right d k)

theorem permutationGraph_two_balls (g : ℕ)
    (u v : (Fin k × Fin q) ⊕ (Fin d × Fin q)) :
    (radiusBall (permutationGraph π) g u ∪ radiusBall (permutationGraph π) g v).card ≤
      2*(max d k + 1)^g :=
  two_radiusBalls_card_le (permutationGraph π) (max d k) (permutationGraph_degree_bound π) g u v

/-- A matching with more edges than a forbidden vertex set has an edge
whose two endpoints both avoid that set. -/
theorem matching_edge_avoids {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin q × Bool → V) (hp : Function.Injective p) (S : Finset V)
    (hsize : S.card < q) :
    ∃ x, p (x,false) ∉ S ∧ p (x,true) ∉ S := by
  classical
  by_contra hn
  have hc (x : Fin q) : ∃ b, p (x,b) ∈ S := by
    by_cases h : p (x,false) ∈ S
    · exact ⟨false,h⟩
    · refine ⟨true,?_⟩
      by_contra ht
      exact hn ⟨x,h,ht⟩
  choose b hb using hc
  let f : Fin q → {v // v ∈ S} := fun x => ⟨p (x,b x),hb x⟩
  have hf : Function.Injective f := by
    intro x y h
    exact congrArg Prod.fst (hp (congrArg Subtype.val h))
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  omega

def matchingPort (b : Fin k) (a : Fin d) :
    Fin q × Bool → (Fin k × Fin q) ⊕ (Fin d × Fin q) :=
  fun p => if p.2 then Sum.inr (a,π b a p.1) else Sum.inl (b,p.1)

theorem matchingPort_injective (b : Fin k) (a : Fin d) :
    Function.Injective (matchingPort π b a) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  cases s <;> cases t
  · simpa [matchingPort] using h
  · simp [matchingPort] at h
  · simp [matchingPort] at h
  · have he : π b a x = π b a y := by simpa [matchingPort] using h
    simp [(π b a).injective he]

theorem exists_distant_matching_edge (b : Fin k) (a : Fin d) (g : ℕ)
    (u v : (Fin k × Fin q) ⊕ (Fin d × Fin q))
    (hq : 2*(max d k+1)^g < q) :
    ∃ x : Fin q,
      Sum.inl (b,x) ∉ radiusBall (permutationGraph π) g u ∪ radiusBall (permutationGraph π) g v ∧
      Sum.inr (a,π b a x) ∉ radiusBall (permutationGraph π) g u ∪ radiusBall (permutationGraph π) g v := by
  have hs := (permutationGraph_two_balls π g u v).trans_lt hq
  obtain ⟨x,hx,hy⟩ := matching_edge_avoids (matchingPort π b a)
    (matchingPort_injective π b a) _ hs
  exact ⟨x,hx,hy⟩

#print axioms permutationCoverIso
#print axioms permutationGraph_two_balls
#print axioms exists_distant_matching_edge

end LiLi.Generalizations.BGS
