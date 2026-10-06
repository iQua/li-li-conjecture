import RoutingMetric
import InputFamily

/-! Shortest integral walk costs and their exact Lipschitz certificates. -/
namespace LiLi.Generalizations.Graph.WeightedWalkPotential
open LiLi.InputFamily LiLi.RoutingMetric
attribute [local instance] Classical.propDecidable
variable {V E : Type*} (G : EdgeGraph V E)

theorem exists_UWalk {u v : V} (p : (G.deleted ∅).Walk u v) :
    ∃ q : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v,
      q.hops = p.length := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons u w v h p ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨e,_,he⟩ := h
    rcases he with ⟨hu,hw⟩ | ⟨hu,hw⟩
    · subst u
      subst w
      exact ⟨.forward e q,by simp [UWalk.hops,SimpleGraph.Walk.length,hq,Nat.add_comm]⟩
    · subst u
      subst w
      exact ⟨.backward e q,by simp [UWalk.hops,SimpleGraph.Walk.length,hq,Nat.add_comm]⟩

noncomputable def ofSimpleWalk {u v : V} (p : (G.deleted ∅).Walk u v) :
    UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v :=
  Classical.choose (exists_UWalk G p)

theorem ofSimpleWalk_hops {u v : V} (p : (G.deleted ∅).Walk u v) :
    (ofSimpleWalk G p).hops = p.length := Classical.choose_spec (exists_UWalk G p)

noncomputable def toSimpleWalk {u v : V}
    (p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v) :
    (G.deleted ∅).Walk u v := by
  induction p with
  | nil => exact .nil
  | forward e p ih => exact .cons ⟨e,by simp,Or.inl ⟨rfl,rfl⟩⟩ ih
  | backward e p ih => exact .cons ⟨e,by simp,Or.inr ⟨rfl,rfl⟩⟩ ih

theorem toSimpleWalk_length {u v : V}
    (p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v) :
    (toSimpleWalk G p).length = p.hops := by
  induction p with
  | nil => rfl
  | forward e p ih => simpa [toSimpleWalk,SimpleGraph.Walk.length,UWalk.hops,Nat.add_comm] using ih
  | backward e p ih => simpa [toSimpleWalk,SimpleGraph.Walk.length,UWalk.hops,Nat.add_comm] using ih

variable (ell : E → ℕ) (s : V)
variable (reach : ∀ v, Nonempty (UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s v))

include reach
theorem cost_exists (v : V) :
    ∃ n : ℕ, ∃ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s v,
      p.marks ell = n := by
  obtain ⟨p⟩ := reach v
  exact ⟨p.marks ell,p,rfl⟩

noncomputable def distance (v : V) : ℕ := Nat.find (cost_exists G ell s reach v)
noncomputable def shortest (v : V) :
    UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s v :=
  Classical.choose (Nat.find_spec (cost_exists G ell s reach v))

theorem shortest_cost (v : V) :
    (shortest G ell s reach v).marks ell = distance G ell s reach v :=
  Classical.choose_spec (Nat.find_spec (cost_exists G ell s reach v))

theorem distance_le {v : V}
    (p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s v) :
    distance G ell s reach v ≤ p.marks ell :=
  Nat.find_min' (cost_exists G ell s reach v) ⟨p,rfl⟩

@[simp] theorem distance_self : distance G ell s reach s = 0 :=
  Nat.eq_zero_of_le_zero (distance_le G ell s reach (.nil s))

theorem distance_edge_forward (e : E) :
    distance G ell s reach (G.endpoint e true) ≤
      distance G ell s reach (G.endpoint e false)+ell e := by
  have h := distance_le G ell s reach
    ((shortest G ell s reach (G.endpoint e false)).append (.forward e (.nil _)))
  simpa [UWalk.marks_append,UWalk.marks,shortest_cost] using h

theorem distance_edge_backward (e : E) :
    distance G ell s reach (G.endpoint e false) ≤
      distance G ell s reach (G.endpoint e true)+ell e := by
  have h := distance_le G ell s reach
    ((shortest G ell s reach (G.endpoint e true)).append (.backward e (.nil _)))
  simpa [UWalk.marks_append,UWalk.marks,shortest_cost] using h

omit reach s in
theorem length_nat {u v : V}
    (p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v) :
    p.length (fun e => (ell e : ℤ)) = (p.marks ell : ℤ) := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [UWalk.length,UWalk.marks,ih]
  | backward e p ih => simp [UWalk.length,UWalk.marks,ih]

theorem distance_lower (t : V) (b : ℤ)
    (h : ∀ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) s t,
      b ≤ p.length (fun e => (ell e : ℤ))) : b ≤ (distance G ell s reach t : ℤ) := by
  have hh := h (shortest G ell s reach t)
  simpa only [length_nat,shortest_cost] using hh

omit reach in
/-- Every undirected walk obeys any two-sided unit Lipschitz potential. -/
theorem hops_lower {W F : Type*} (tail head : F → W) (d : W → ℕ)
    (hf : ∀ e, d (head e) ≤ d (tail e)+1)
    (hb : ∀ e, d (tail e) ≤ d (head e)+1)
    {u v : W} (p : UWalk tail head u v) : d v ≤ d u+p.hops := by
  induction p with
  | nil => simp [UWalk.hops]
  | forward e p ih => have := hf e; simp only [UWalk.hops]; omega
  | backward e p ih => have := hb e; simp only [UWalk.hops]; omega

#print axioms distance_edge_forward
#print axioms distance_lower
#print axioms hops_lower
end LiLi.Generalizations.Graph.WeightedWalkPotential
