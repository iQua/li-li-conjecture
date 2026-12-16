import WeightedGraphDistance
import TollToMixture

namespace FractionalRouting.GraphMetric

open SimpleGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V I : Type} {G : SimpleGraph V} [Fintype I] [Fintype (Link G)]

/-- How often the physical edge occurs in the list (both directions count). -/
noncomputable def visits (e : Link G) (xs : List (Link G)) : Nat := by
  classical exact xs.countP fun x => decide (e = x)

omit [Fintype (Link G)] in
private theorem visits_cons (e x : Link G) (xs : List (Link G)) :
    visits e (x :: xs) = visits e xs + (if e = x then 1 else 0) := by
  classical
  simp [visits, List.countP_cons]

omit [Fintype I] in
theorem sum_visits_price (w : Link G → Nat) (xs : List (Link G)) :
    ∑ e, w e * visits e xs = ((xs.map w).sum) := by
  classical
  induction xs with
  | nil => simp [visits]
  | cons x xs ih =>
    simp only [visits_cons, Nat.mul_add, Finset.sum_add_distrib,
      List.map_cons, List.sum_cons, ih]
    have hx : (∑ e, w e * (if e = x then 1 else 0)) = w x := by
      simp [mul_ite]
    rw [hx,Nat.add_comm]

abbrev RouteAssignment (G : SimpleGraph V) (src dst : I → V) :=
  ∀ i : I, G.Path (src i) (dst i)

noncomputable def routeLoad (src dst : I → V) (p : RouteAssignment G src dst)
    (e : Link G) : Nat :=
  ∑ i, visits e (walkEdges (p i).val)

theorem toll_on_route_load (src dst : I → V) (r : RouteAssignment G src dst)
    (w : Link G → Nat) :
    (∑ e, w e * routeLoad src dst r e) = ∑ i, WalkCost w (r i).val := by
  classical
  simp only [routeLoad, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact sum_visits_price w (walkEdges (r i).val)

/-- The receiver's scalar-level rate demands become a genuine finite path
    mixture on the original graph: one simple path per scalar in each atom,
    with real nonnegative weights summing to one and common edge budgets.
    The only hypothesis beyond finite connected supply is the cost inequality
    for shortest-path distances at all integer nonnegative edge tolls. -/
theorem exists_fractional_graph_routing [Fintype V] (hconn : G.Connected)
    (src dst : I → V) (cap : Link G → Nat)
    (hcost : ∀ w : Link G → Nat,
      (∑ i, distance G w (src i) (dst i)) ≤ ∑ e, w e * cap e) :
    ∃ (B : Type) (_ : Fintype B) (p : B → ℝ) (routes : B → RouteAssignment G src dst),
      (∀ β, 0 ≤ p β) ∧ ∑ β, p β = 1 ∧
      ∀ e, ∑ β, p β * (routeLoad src dst (routes β) e : ℝ) ≤ (cap e : ℝ) := by
  classical
  have h : ∀ w : Link G → Nat, ∃ r : RouteAssignment G src dst,
      ∑ e, w e * routeLoad src dst r e ≤ ∑ e, w e * cap e := by
    intro w
    choose r mine using (fun i : I => shortest_path w (hconn (src i) (dst i)))
    refine ⟨r, ?_⟩
    rw [toll_on_route_load]
    simpa only [mine] using hcost w
  exact FractionalRouting.exists_fractional_mixture_of_nat (routeLoad src dst) cap h

end
end FractionalRouting.GraphMetric

#print axioms FractionalRouting.GraphMetric.exists_fractional_graph_routing

