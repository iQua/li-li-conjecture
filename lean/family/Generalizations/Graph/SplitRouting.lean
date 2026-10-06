import Generalizations.Graph.SplitGraph
import RoutingMetric

/-!
# Projection of every undirected split-graph walk

Internal edges contract to stationary walks. Every original strand-edge
identity keeps exactly its traversal count, including backward traversals.
-/

namespace LiLi.Generalizations.Graph.Split

open LiLi.WireNetwork LiLi.RoutingMetric
open scoped BigOperators

private def castEndpoints {V E : Type*} {tail head : E → V}
    {u v u' v' : V} (hu : u = u') (hv : v = v')
    (p : UWalk tail head u v) : UWalk tail head u' v' := by
  subst u'
  subst v'
  exact p

private theorem castEndpoints_marks {V E : Type*} {tail head : E → V}
    {u v u' v' : V} (hu : u = u') (hv : v = v')
    (p : UWalk tail head u v) (f : E → ℕ) :
    (castEndpoints hu hv p).marks f = p.marks f := by
  subst u'
  subst v'
  rfl

variable {N M : ℕ} (C : Circuit N M)

noncomputable def edgeProjection (e : Edge C) :
    UWalk C.tail C.head (project C (tail C e)) (project C (head C e)) :=
  match e with
  | Sum.inl e => castEndpoints (project_wireTail C e).symm
      (project_wireHead C e).symm (.forward e (.nil (C.head e)))
  | Sum.inr q => .nil (C.gate q)

theorem edgeProjection_marks (e : Edge C) (f : C.Edge → ℕ) :
    (edgeProjection C e).marks f = Sum.elim f (fun _ => 0) e := by
  cases e with
  | inl e =>
    change (castEndpoints (project_wireTail C e).symm (project_wireHead C e).symm
      (UWalk.forward e (UWalk.nil (C.head e)))).marks f = f e
    rw [castEndpoints_marks]
    simp [UWalk.marks]
  | inr q => rfl

noncomputable def projectWalk {u v : Vertex C}
    (p : UWalk (tail C) (head C) u v) :
    UWalk C.tail C.head (project C u) (project C v) :=
  p.mapWalk (project C) (edgeProjection C)

theorem projectWalk_marks {u v : Vertex C}
    (p : UWalk (tail C) (head C) u v) (f : C.Edge → ℕ) :
    (projectWalk C p).marks f = p.marks (Sum.elim f (fun _ => 0)) := by
  rw [projectWalk, UWalk.mapWalk_marks]
  congr 1
  funext e
  exact edgeProjection_marks C e f

theorem projectWalk_edgeUsage {u v : Vertex C}
    (p : UWalk (tail C) (head C) u v) (e : C.Edge) :
    (projectWalk C p).edgeUsage e = p.edgeUsage (Sum.inl e) := by
  classical
  unfold UWalk.edgeUsage
  rw [projectWalk_marks]
  congr 1
  funext a
  cases a <;> simp

def inheritedLength (ell : C.Edge → ℤ) : Edge C → ℤ :=
  Sum.elim ell (fun _ => 0)

theorem projectWalk_length {u v : Vertex C}
    (p : UWalk (tail C) (head C) u v) (ell : C.Edge → ℤ) :
    (projectWalk C p).length ell = p.length (inheritedLength C ell) := by
  classical
  rw [UWalk.length_eq_usage, UWalk.length_eq_usage]
  simp only [Fintype.sum_sum_type, inheritedLength, Sum.elim_inl, Sum.elim_inr,
    zero_mul, Finset.sum_const_zero, add_zero, projectWalk_edgeUsage]

/-- Any all-walk metric bound survives contraction without restricting routes. -/
theorem inherited_distance_lower (ell : C.Edge → ℤ) (a b : Vertex C) (d : ℤ)
    (h : ∀ p : UWalk C.tail C.head (project C a) (project C b), d ≤ p.length ell)
    (p : UWalk (tail C) (head C) a b) :
    d ≤ p.length (inheritedLength C ell) := by
  rw [← projectWalk_length]
  exact h (projectWalk C p)

theorem inherited_budget (ell : C.Edge → ℤ) :
    (∑ e, inheritedLength C ell e) = ∑ e, ell e := by
  simp [inheritedLength, Fintype.sum_sum_type]

/-- An arbitrary finite real-weighted routing keeps exactly each old edge load.
No temporal orientation or integrality constraint is imposed on its walks. -/
theorem projected_load {I : Type*} [Fintype I]
    {P : I → Type*} [∀ i, Fintype (P i)] (source sink : I → Vertex C)
    (route : ∀ i, P i → UWalk (tail C) (head C) (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (e : C.Edge) :
    (∑ i, ∑ p, flow i p * ((projectWalk C (route i p)).edgeUsage e : ℝ)) =
      ∑ i, ∑ p, flow i p * ((route i p).edgeUsage (Sum.inl e) : ℝ) := by
  classical
  simp only [projectWalk_edgeUsage]

#print axioms projectWalk_edgeUsage
#print axioms projectWalk_length
#print axioms inherited_distance_lower
#print axioms projected_load

end LiLi.Generalizations.Graph.Split
