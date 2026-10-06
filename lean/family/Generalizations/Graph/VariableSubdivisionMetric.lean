import Generalizations.Graph.VariableSubdivision
import Generalizations.Graph.WeightedWalkPotential

/-! All undirected subdivided walks obey the original weighted-distance certificate.
The proof extends an actual shortest-walk potential to private path vertices. -/
namespace LiLi.Generalizations.Graph.VariableSubdivision
open LiLi.InputFamily LiLi.RoutingMetric
variable {V E : Type*} (G : EdgeGraph V E) (a : E → ℕ)
variable (d : V → ℕ)

def along (e : E) (j : ℕ) : ℕ :=
  min (d (G.endpoint e false)+j) (d (G.endpoint e true)+(a e+2-j))

def potential : Vertex (V := V) a → ℕ
  | Sum.inl v => d v
  | Sum.inr ⟨e,j⟩ => along G a d e (j.val+1)

variable (hf : ∀ e, d (G.endpoint e true) ≤ d (G.endpoint e false)+(a e+2))
variable (hb : ∀ e, d (G.endpoint e false) ≤ d (G.endpoint e true)+(a e+2))

include hb in
theorem potential_tail (e : Edge a) : potential G a d (tail G a e) = along G a d e.1 e.2.val := by
  unfold tail
  split_ifs with h
  · simp only [potential,along,h,Nat.add_zero,Nat.sub_zero]
    exact (Nat.min_eq_left (hb e.1)).symm
  · simp only [potential]
    congr 1
    omega

include hf in
theorem potential_head (e : Edge a) : potential G a d (head G a e) = along G a d e.1 (e.2.val+1) := by
  unfold head
  split_ifs with h
  · simp only [potential,along,h]
    have hh := hf e.1
    omega
  · rfl

include hf hb in
theorem potential_forward (e : Edge a) : potential G a d (head G a e) ≤ potential G a d (tail G a e)+1 := by
  rw [potential_head G a d hf,potential_tail G a d hb]
  have hj := e.2.isLt
  unfold along
  omega

include hf hb in
theorem potential_backward (e : Edge a) : potential G a d (tail G a e) ≤ potential G a d (head G a e)+1 := by
  rw [potential_head G a d hf,potential_tail G a d hb]
  have hj := e.2.isLt
  unfold along
  omega

omit d hf hb in
theorem walk_lower (s t : V) (b : ℤ)
    (reach : ∀ v, Nonempty (UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s v))
    (hd : ∀ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s t,
      b ≤ p.length (fun e => (a e+2 : ℕ)))
    (p : UWalk (tail G a) (head G a) (Sum.inl s) (Sum.inl t)) : b ≤ (p.hops : ℤ) := by
  let ell : E → ℕ := fun e => a e+2
  let d := WeightedWalkPotential.distance G ell s reach
  have hf : ∀ e, d (G.endpoint e true) ≤ d (G.endpoint e false)+(a e+2) :=
    WeightedWalkPotential.distance_edge_forward G ell s reach
  have hb : ∀ e, d (G.endpoint e false) ≤ d (G.endpoint e true)+(a e+2) :=
    WeightedWalkPotential.distance_edge_backward G ell s reach
  have hp := WeightedWalkPotential.hops_lower (tail G a) (head G a) (potential G a d)
    (potential_forward G a d hf hb) (potential_backward G a d hf hb) p
  have hs : d s = 0 := WeightedWalkPotential.distance_self G ell s reach
  have ht : b ≤ (d t : ℤ) := WeightedWalkPotential.distance_lower G ell s reach t b hd
  simp only [potential,hs,Nat.zero_add] at hp
  exact ht.trans (by exact_mod_cast hp)

#print axioms walk_lower
end LiLi.Generalizations.Graph.VariableSubdivision
