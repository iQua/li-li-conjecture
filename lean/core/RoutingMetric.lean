import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import WireNetwork

/-!
# Conditional routing metric for the Li–Li candidate

This file proves the ordinary shared-capacity fractional-routing weak dual
inequality, not an integral-routing or time-respecting-routing substitute.
The original target is Li and Li, Allerton 2004, §3.2, Propositions 3.1–3.4.

Every undirected walk below retains edge identities and traversal multiplicity.
The concrete wire graph, its strand budget, and the physical projection are
proved below. The final candidate application still requires instantiating the
local physical/layer metadata from its compiler and the physical input-family
existence theorem. Those obligations are not replaced by axioms or by assuming
the desired metric inequality. All conditional hypotheses are visible.
-/

namespace LiLi.RoutingMetric

open scoped BigOperators

section FractionalRouting

variable {I E : Type*} [Fintype I] [Fintype E]
variable (P : I → Type*) [∀ i, Fintype (P i)]

/-- Weak duality for arbitrary nonnegative real path weights. Both orientations
of an undirected edge must contribute to the same `usage` and `capacity` entry.
The finite route family can be any finite support of routes, including routes
with repeated edges; no integrality or forward-time hypothesis occurs. -/
theorem fractional_weak_duality
    (flow : ∀ i, P i → ℝ) (usage : ∀ i, P i → E → ℝ)
    (ell capacity : E → ℝ) (dist : I → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (_usage_nonneg : ∀ i p e, 0 ≤ usage i p e)
    (ell_nonneg : ∀ e, 0 ≤ ell e)
    (dist_nonneg : ∀ i, 0 ≤ dist i)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (path_lower : ∀ i p, dist i ≤ ∑ e, ell e * usage i p e)
    (shared_capacity : ∀ e, (∑ i, ∑ p, flow i p * usage i p e) ≤ capacity e) :
    r * (∑ i, dist i) ≤ ∑ e, ell e * capacity e := by
  calc
    r * (∑ i, dist i) = ∑ i, r * dist i := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (∑ p, flow i p) * dist i := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (demand i) (dist_nonneg i)
    _ = ∑ i, ∑ p, flow i p * dist i := by simp_rw [Finset.sum_mul]
    _ ≤ ∑ i, ∑ p, flow i p * (∑ e, ell e * usage i p e) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (path_lower i p) (flow_nonneg i p)
    _ = ∑ i, ∑ e, ∑ p, ell e * (flow i p * usage i p e) := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ e, ell e * (∑ i, ∑ p, flow i p * usage i p e) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ e, ell e * capacity e := by
      exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (shared_capacity e) (ell_nonneg e)

/-- A lower bound on the sum of demand distances yields the same dual bound. -/
theorem certificate_weak_duality
    (flow : ∀ i, P i → ℝ) (usage : ∀ i, P i → E → ℝ)
    (ell capacity : E → ℝ) (dist : I → ℝ) (r H : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (usage_nonneg : ∀ i p e, 0 ≤ usage i p e)
    (ell_nonneg : ∀ e, 0 ≤ ell e)
    (dist_nonneg : ∀ i, 0 ≤ dist i) (r_nonneg : 0 ≤ r)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (path_lower : ∀ i p, dist i ≤ ∑ e, ell e * usage i p e)
    (shared_capacity : ∀ e, (∑ i, ∑ p, flow i p * usage i p e) ≤ capacity e)
    (distance_sum : H ≤ ∑ i, dist i) :
    r * H ≤ ∑ e, ell e * capacity e := by
  exact (mul_le_mul_of_nonneg_left distance_sum r_nonneg).trans
    (fractional_weak_duality P flow usage ell capacity dist r flow_nonneg
      usage_nonneg ell_nonneg dist_nonneg demand path_lower shared_capacity)

end FractionalRouting

section UndirectedWalks

variable {V E : Type*} (tail head : E → V)

/-- Explicit undirected finite walks on an edge-labelled multigraph. `forward`
and `backward` use the same edge identity, hence share its capacity. -/
inductive UWalk : V → V → Type _
  | nil (v : V) : UWalk v v
  | forward (e : E) {v : V} : UWalk (head e) v → UWalk (tail e) v
  | backward (e : E) {v : V} : UWalk (tail e) v → UWalk (head e) v

namespace UWalk

variable {tail head}

def append {u v w : V} (p : UWalk tail head u v) (q : UWalk tail head v w) :
    UWalk tail head u w :=
  match p with
  | .nil _ => q
  | .forward e p => .forward e (append p q)
  | .backward e p => .backward e (append p q)

def length (ell : E → ℤ) {u v : V} : UWalk tail head u v → ℤ
  | .nil _ => 0
  | .forward e p => ell e + length ell p
  | .backward e p => ell e + length ell p

def hops {u v : V} : UWalk tail head u v → ℕ
  | .nil _ => 0
  | .forward _ p => 1 + hops p
  | .backward _ p => 1 + hops p

def marks (q : E → ℕ) {u v : V} : UWalk tail head u v → ℕ
  | .nil _ => 0
  | .forward e p => q e + marks q p
  | .backward e p => q e + marks q p

def backwardCost (alpha : E → ℤ) {u v : V} : UWalk tail head u v → ℤ
  | .nil _ => 0
  | .forward _ p => backwardCost alpha p
  | .backward e p => alpha e + backwardCost alpha p

def IsForward {u v : V} : UWalk tail head u v → Prop
  | .nil _ => True
  | .forward _ p => IsForward p
  | .backward _ _ => False

@[simp] theorem length_append (ell : E → ℤ) {u v w : V}
    (p : UWalk tail head u v) (q : UWalk tail head v w) :
    length ell (p.append q) = length ell p + length ell q := by
  induction p with
  | nil => simp [append, length]
  | forward e p ih => simp [append, length, ih, add_assoc]
  | backward e p ih => simp [append, length, ih, add_assoc]

@[simp] theorem hops_append {u v w : V}
    (p : UWalk tail head u v) (q : UWalk tail head v w) :
    hops (p.append q) = hops p + hops q := by
  induction p with
  | nil => simp [append, hops]
  | forward e p ih => simp [append, hops, ih, Nat.add_assoc]
  | backward e p ih => simp [append, hops, ih, Nat.add_assoc]

@[simp] theorem marks_append (q : E → ℕ) {u v w : V}
    (p : UWalk tail head u v) (p' : UWalk tail head v w) :
    marks q (p.append p') = marks q p + marks q p' := by
  induction p with
  | nil => simp [append, marks]
  | forward e p ih => simp [append, marks, ih, Nat.add_assoc]
  | backward e p ih => simp [append, marks, ih, Nat.add_assoc]

/-- The signed temporal increments telescope along *every* undirected walk.
The extra cost counts all backward traversals with multiplicity. -/
theorem temporal_telescope (tau : V → ℤ) {u v : V} (p : UWalk tail head u v) :
    length (fun e => tau (head e) - tau (tail e)) p =
      tau v - tau u +
        2 * backwardCost (fun e => tau (head e) - tau (tail e)) p := by
  induction p with
  | nil v => simp [length, backwardCost]
  | forward e p ih => simp only [length, backwardCost]; omega
  | backward e p ih => simp only [length, backwardCost]; omega

theorem backwardCost_nonneg (alpha : E → ℤ) (h : ∀ e, 0 ≤ alpha e)
    {u v : V} (p : UWalk tail head u v) : 0 ≤ backwardCost alpha p := by
  induction p with
  | nil => simp [backwardCost]
  | forward e p ih => exact ih
  | backward e p ih => exact add_nonneg (h e) ih

theorem backwardCost_pos (alpha : E → ℤ) (h : ∀ e, 1 ≤ alpha e)
    {u v : V} (p : UWalk tail head u v) (hp : ¬ p.IsForward) :
    1 ≤ backwardCost alpha p := by
  induction p with
  | nil => exact False.elim (hp trivial)
  | forward e p ih => exact ih hp
  | backward e p ih =>
    have hb := backwardCost_nonneg alpha (fun e => le_trans (by omega) (h e)) p
    change 1 ≤ alpha e + backwardCost alpha p
    linarith [h e]

theorem marked_length (alpha : E → ℤ) (q : E → ℕ)
    {u v : V} (p : UWalk tail head u v) :
    length (fun e => alpha e + 2 * (q e : ℤ)) p =
      length alpha p + 2 * (marks q p : ℤ) := by
  induction p with
  | nil => simp [length, marks]
  | forward e p ih => simp [length, marks, ih]; ring
  | backward e p ih => simp [length, marks, ih]; ring

theorem temporal_length_lower (tau : V → ℤ)
    (h : ∀ e, tau (tail e) < tau (head e)) (q : E → ℕ)
    {u v : V} (p : UWalk tail head u v) :
    tau v - tau u ≤ length (fun e => tau (head e) - tau (tail e) + 2 * (q e : ℤ)) p := by
  rw [marked_length, temporal_telescope]
  have hb := backwardCost_nonneg (fun e => tau (head e) - tau (tail e))
    (fun e => by have := h e; omega) p
  have hm : (0 : ℤ) ≤ p.marks q := by exact_mod_cast Nat.zero_le _
  omega

theorem backward_length_bonus (tau : V → ℤ)
    (h : ∀ e, tau (tail e) < tau (head e)) (q : E → ℕ)
    {u v : V} (p : UWalk tail head u v) (hp : ¬ p.IsForward) :
    tau v - tau u + 2 ≤
      length (fun e => tau (head e) - tau (tail e) + 2 * (q e : ℤ)) p := by
  rw [marked_length, temporal_telescope]
  have hb := backwardCost_pos (fun e => tau (head e) - tau (tail e))
    (fun e => by have := h e; omega) p hp
  have hm : (0 : ℤ) ≤ p.marks q := by exact_mod_cast Nat.zero_le _
  omega

theorem marked_length_bonus (tau : V → ℤ)
    (h : ∀ e, tau (tail e) < tau (head e)) (q : E → ℕ)
    {u v : V} (p : UWalk tail head u v) (hp : 1 ≤ p.marks q) :
    tau v - tau u + 2 ≤
      length (fun e => tau (head e) - tau (tail e) + 2 * (q e : ℤ)) p := by
  rw [marked_length, temporal_telescope]
  have hb := backwardCost_nonneg (fun e => tau (head e) - tau (tail e))
    (fun e => by have := h e; omega) p
  have hm : (1 : ℤ) ≤ p.marks q := by exact_mod_cast hp
  omega

/-- Traversal count for one undirected edge; forward and backward traversals
contribute to the same count. -/
def edgeUsage [DecidableEq E] (e : E) {u v : V} (p : UWalk tail head u v) : ℕ :=
  p.marks (fun e' => if e' = e then 1 else 0)

theorem length_eq_usage [Fintype E] [DecidableEq E] (ell : E → ℤ)
    {u v : V} (p : UWalk tail head u v) :
    p.length ell = ∑ e, ell e * (p.edgeUsage e : ℤ) := by
  induction p with
  | nil => simp [length, edgeUsage, marks]
  | forward e p ih =>
    simpa [length, edgeUsage, marks, Nat.cast_add, mul_add,
      Finset.sum_add_distrib, mul_ite] using ih
  | backward e p ih =>
    simpa [length, edgeUsage, marks, Nat.cast_add, mul_add,
      Finset.sum_add_distrib, mul_ite] using ih

theorem length_eq_real_usage [Fintype E] [DecidableEq E] (ell : E → ℤ)
    {u v : V} (p : UWalk tail head u v) :
    (p.length ell : ℝ) = ∑ e, (ell e : ℝ) * (p.edgeUsage e : ℝ) := by
  exact_mod_cast p.length_eq_usage ell

theorem forward_time_le (tau : V → ℤ)
    (temporal : ∀ e, tau (tail e) < tau (head e))
    {u v : V} (p : UWalk tail head u v) (hp : p.IsForward) : tau u ≤ tau v := by
  induction p with
  | nil => exact le_refl _
  | forward e p ih => exact (le_of_lt (temporal e)).trans (ih hp)
  | backward e p ih => exact hp.elim

theorem first_forward_edge {u v : V} (p : UWalk tail head u v)
    (hp : p.IsForward) (hne : u ≠ v) :
    ∃ e, tail e = u ∧ ∃ rest : UWalk tail head (head e) v, rest.IsForward := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | forward e p => exact ⟨e, rfl, p, hp⟩
  | backward e p => exact hp.elim

def reverse {u v : V} : UWalk tail head u v → UWalk tail head v u
  | .nil v => .nil v
  | .forward e p => p.reverse.append (.backward e (.nil _))
  | .backward e p => p.reverse.append (.forward e (.nil _))

@[simp] theorem hops_reverse {u v : V} (p : UWalk tail head u v) :
    p.reverse.hops = p.hops := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [reverse, hops, ih, Nat.add_comm]
  | backward e p ih => simp [reverse, hops, ih, Nat.add_comm]

@[simp] theorem marks_reverse (q : E → ℕ) {u v : V} (p : UWalk tail head u v) :
    p.reverse.marks q = p.marks q := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [reverse, marks, ih, Nat.add_comm]
  | backward e p ih => simp [reverse, marks, ih, Nat.add_comm]

def mapWalk {PV PE : Type*} {pt ph : PE → PV}
    (vertexMap : V → PV)
    (edgeMap : ∀ e, UWalk pt ph (vertexMap (tail e)) (vertexMap (head e)))
    {u v : V} : UWalk tail head u v → UWalk pt ph (vertexMap u) (vertexMap v)
  | .nil v => .nil _
  | .forward e p => (edgeMap e).append (p.mapWalk vertexMap edgeMap)
  | .backward e p => (edgeMap e).reverse.append (p.mapWalk vertexMap edgeMap)

theorem mapWalk_marks {PV PE : Type*} {pt ph : PE → PV}
    (vertexMap : V → PV)
    (edgeMap : ∀ e, UWalk pt ph (vertexMap (tail e)) (vertexMap (head e)))
    (cut : PE → ℕ) {u v : V} (p : UWalk tail head u v) :
    (p.mapWalk vertexMap edgeMap).marks cut =
      p.marks (fun e => (edgeMap e).marks cut) := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [mapWalk, marks, ih]
  | backward e p ih => simp [mapWalk, marks, ih]

theorem mapWalk_hops {PV PE : Type*} {pt ph : PE → PV}
    (vertexMap : V → PV)
    (edgeMap : ∀ e, UWalk pt ph (vertexMap (tail e)) (vertexMap (head e)))
    {u v : V} (p : UWalk tail head u v) :
    (p.mapWalk vertexMap edgeMap).hops =
      p.marks (fun e => (edgeMap e).hops) := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [mapWalk, marks, ih]
  | backward e p ih => simp [mapWalk, marks, ih]

/-- A local phase cost telescopes on every forward route. This phase may stay
constant at local gates; strict temporal increase is not required here. -/
theorem forward_marks_le_potential (phase : V → ℤ) (q : E → ℕ)
    (edge_bound : ∀ e, (q e : ℤ) ≤ phase (head e) - phase (tail e))
    {u v : V} (p : UWalk tail head u v) (hp : p.IsForward) :
    (p.marks q : ℤ) ≤ phase v - phase u := by
  induction p with
  | nil => simp [marks]
  | forward e p ih =>
    have h := ih hp
    have he := edge_bound e
    simp only [marks, Nat.cast_add]
    omega
  | backward e p ih => exact hp.elim

theorem forward_map_hops_le {PV PE : Type*} {pt ph : PE → PV}
    (vertexMap : V → PV)
    (edgeMap : ∀ e, UWalk pt ph (vertexMap (tail e)) (vertexMap (head e)))
    (phase : V → ℤ)
    (edge_bound : ∀ e, ((edgeMap e).hops : ℤ) ≤ phase (head e) - phase (tail e))
    {u v : V} (p : UWalk tail head u v) (hp : p.IsForward) :
    ((p.mapWalk vertexMap edgeMap).hops : ℤ) ≤ phase v - phase u := by
  rw [mapWalk_hops]
  exact p.forward_marks_le_potential phase _ edge_bound hp

end UWalk
end UndirectedWalks

section ActualWalkFlows

/-- The weak dual specialized to actual edge-labelled undirected walks.
It bounds arbitrary real flow weights, and the load sums both directions
using the traversal multiplicity proved equal to path length above. -/
theorem undirected_fractional_duality
    {V E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]
    (tail head : E → V) (source sink : I → V)
    (P : I → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk tail head (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (ell : E → ℤ) (capacity : E → ℝ)
    (dist : I → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (ell_nonneg : ∀ e, 0 ≤ ell e) (dist_nonneg : ∀ i, 0 ≤ dist i)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (path_lower : ∀ i p, dist i ≤ ((route i p).length ell : ℝ))
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ capacity e) :
    r * (∑ i, dist i) ≤ ∑ e, (ell e : ℝ) * capacity e := by
  apply fractional_weak_duality P flow
    (fun i p e => ((route i p).edgeUsage e : ℝ)) (fun e => (ell e : ℝ))
    capacity dist r flow_nonneg
  · intro i p e
    positivity
  · intro e
    exact_mod_cast ell_nonneg e
  · exact dist_nonneg
  · exact demand
  · intro i p
    simpa only [UWalk.length_eq_real_usage] using path_lower i p
  · exact shared_capacity

end ActualWalkFlows

section PhysicalProjection

variable {V E : Type*} {tail head : E → V}

/-- `true` denotes the control port. The control-to-control comparison walk
deliberately traverses the physical edge twice, in opposite directions. -/
def portHost (e : E) (control : Bool) : V :=
  if control then tail e else head e

def passage (e : E) : (input output : Bool) →
    UWalk tail head (portHost (tail := tail) (head := head) e input)
      (portHost (tail := tail) (head := head) e output)
  | true, true => .forward e (.backward e (.nil _))
  | true, false => .forward e (.nil _)
  | false, true => .backward e (.nil _)
  | false, false => .nil _

/-- Both control incidences are counted, including when they are on the same
wire in another representation. All four graph-theoretic passages are allowed. -/
theorem passage_hops (e : E) (input output : Bool) :
    (passage (tail := tail) (head := head) e input output).hops =
      (if input then 1 else 0) + (if output then 1 else 0) := by
  cases input <;> cases output <;> rfl

theorem passage_hops_le_two (e : E) (input output : Bool) :
    (passage (tail := tail) (head := head) e input output).hops ≤ 2 := by
  rw [passage_hops]
  cases input <;> cases output <;> decide

theorem passage_marks (e : E) (input output : Bool) (q : E → ℕ) :
    (passage (tail := tail) (head := head) e input output).marks q =
      (if input then q e else 0) + (if output then q e else 0) := by
  cases input <;> cases output <;> simp [passage, UWalk.marks]

/-- The physical deleted-distance hypothesis is expressed on actual walks.
A short projected walk cannot avoid the deleted edge set. -/
theorem short_walk_meets_cut (cut : E → ℕ) {s t : V} (b L : ℕ)
    (deleted_distance : ∀ p : UWalk tail head s t,
      p.marks cut = 0 → b ≤ p.hops)
    (hop_gap : 2 * L < b) (p : UWalk tail head s t)
    (short : p.hops ≤ 2 * L) : 1 ≤ p.marks cut := by
  by_contra hn
  have hz : p.marks cut = 0 := by omega
  have := deleted_distance p hz
  omega

/-- Forgetting parallel-edge identities yields a simple-graph walk of exactly
the same number of hops when every traversed edge avoids the cut. No shortest
path theorem or unproved distance transfer is required. -/
theorem avoiding_walk_to_simpleGraph (G : SimpleGraph V) (cut : E → ℕ)
    (allowed : ∀ e, cut e = 0 → G.Adj (tail e) (head e))
    {u v : V} (p : UWalk tail head u v) (hp : p.marks cut = 0) :
    ∃ w : G.Walk u v, w.length = p.hops := by
  induction p with
  | nil v => exact ⟨.nil, rfl⟩
  | forward e p ih =>
    have he : cut e = 0 := by change cut e + p.marks cut = 0 at hp; omega
    have hp' : p.marks cut = 0 := by change cut e + p.marks cut = 0 at hp; omega
    obtain ⟨w, hw⟩ := ih hp'
    refine ⟨.cons (allowed e he) w, ?_⟩
    simp [UWalk.hops, hw, Nat.add_comm]
  | backward e p ih =>
    have he : cut e = 0 := by change cut e + p.marks cut = 0 at hp; omega
    have hp' : p.marks cut = 0 := by change cut e + p.marks cut = 0 at hp; omega
    obtain ⟨w, hw⟩ := ih hp'
    refine ⟨.cons ((allowed e he).symm) w, ?_⟩
    simp [UWalk.hops, hw, Nat.add_comm]

theorem deleted_distance_from_simpleGraph (G : SimpleGraph V) (cut : E → ℕ)
    (allowed : ∀ e, cut e = 0 → G.Adj (tail e) (head e))
    {s t : V} (b : ℕ) (hd : ∀ w : G.Walk s t, b ≤ w.length) :
    ∀ p : UWalk tail head s t, p.marks cut = 0 → b ≤ p.hops := by
  intro p hp
  obtain ⟨w, hw⟩ := avoiding_walk_to_simpleGraph G cut allowed p hp
  simpa only [hw] using hd w

/-- A fully explicit conditional graph-to-metric interface. The hypotheses
require an actual physical walk for every forward wire walk, with both its
hop bound and exact marked-incidence equality. Constructing this projection
from the concrete layered circuit is a separate obligation. -/
theorem designated_walk_lower
    {WV WE PV PE : Type*} {wt wh : WE → WV} {pt ph : PE → PV}
    (tau : WV → ℤ) (temporal : ∀ e, tau (wt e) < tau (wh e))
    (wireMarks : WE → ℕ) (cut : PE → ℕ)
    {a z : WV} {s t : PV} (b L : ℕ)
    (deleted_distance : ∀ p : UWalk pt ph s t,
      p.marks cut = 0 → b ≤ p.hops)
    (hop_gap : 2 * L < b)
    (projection : ∀ p : UWalk wt wh a z, p.IsForward →
      ∃ projected : UWalk pt ph s t,
        projected.hops ≤ 2 * L ∧ projected.marks cut = p.marks wireMarks)
    (p : UWalk wt wh a z) :
    tau z - tau a + 2 ≤
      p.length (fun e => tau (wh e) - tau (wt e) + 2 * (wireMarks e : ℤ)) := by
  by_cases hp : p.IsForward
  · obtain ⟨projected, hlen, hmarks⟩ := projection p hp
    have hm := short_walk_meets_cut cut b L deleted_distance hop_gap projected hlen
    rw [hmarks] at hm
    exact p.marked_length_bonus tau temporal wireMarks hm
  · exact p.backward_length_bonus tau temporal wireMarks hp

end PhysicalProjection

section LayerCounting

/-- Contiguity and register-disjointness rule out revisiting a cross layer.
`layer i = none` permits local gates, but contiguity forbids inserting one
between two visits to the same cross-layer block. -/
theorem distinct_layer_visits {R A : Type*} [DecidableEq R]
    (n : ℕ) (registers : ℕ → Finset R) (layer : ℕ → Option A)
    (contiguous : ∀ i j k a, i ≤ j → j ≤ k →
      layer i = some a → layer k = some a → layer j = some a)
    (disjoint_layer : ∀ i j a, i < n → j < n → i ≠ j →
      layer i = some a → layer j = some a → Disjoint (registers i) (registers j))
    (adjacent_wire : ∀ i, i + 1 < n →
      ∃ r, r ∈ registers i ∧ r ∈ registers (i + 1))
    {i j : ℕ} {a : A} (hi : i < n) (hj : j < n)
    (hila : layer i = some a) (hjla : layer j = some a) : i = j := by
  suffices hs : ∀ i j, i < j → j < n →
      layer i = some a → layer j = some a → False by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (hs i j hij hj hila hjla)
    · exact hij
    · exact False.elim (hs j i hij hi hjla hila)
  intro i j hij hj hila hjla
  have hnext : i + 1 < n := by omega
  have hl : layer (i + 1) = some a :=
    contiguous i (i + 1) j a (by omega) (by omega) hila hjla
  have hd := disjoint_layer i (i + 1) a (by omega) hnext (by omega) hila hl
  obtain ⟨r, hr, hr'⟩ := adjacent_wire i hnext
  exact (Finset.disjoint_left.mp hd) hr hr'

/-- Once the preceding no-repeat lemma provides injectivity, the number of
visited cross layers is at most the number of available layers. -/
theorem cross_visits_le_layers {A : Type*} [Fintype A]
    (n : ℕ) (cross : Finset (Fin n)) (whichLayer : Fin n → A)
    (no_repeat : Set.InjOn whichLayer cross) : cross.card ≤ Fintype.card A := by
  classical
  calc
    cross.card = (cross.image whichLayer).card :=
      (Finset.card_image_iff.mpr no_repeat).symm
    _ ≤ Fintype.card A := Finset.card_le_univ _

end LayerCounting

section FiniteAccounting

/-- Counting the two marked control ports per marked gate. It is permitted
that different ports, including both ends of a wire, name the same edge. -/
theorem control_port_count {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G]
    (controlIn controlOut : G → E) :
    (∑ e : E, ∑ g : G,
      ((if controlIn g = e then 1 else 0) +
       (if controlOut g = e then 1 else 0) : ℕ)) = 2 * Fintype.card G := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  simp
  omega

/-- All demands, including workspace demands, contribute the baseline;
exactly the designated subset receives the additional two units. -/
theorem all_demand_lower {I : Type*} [Fintype I] [DecidableEq I]
    (designated : Finset I) (dist : I → ℝ) (baseline : ℝ)
    (basic : ∀ i, baseline ≤ dist i)
    (bonus : ∀ i ∈ designated, baseline + 2 ≤ dist i) :
    (Fintype.card I : ℝ) * baseline + 2 * designated.card ≤ ∑ i, dist i := by
  have hpoint : ∀ i, baseline + (if i ∈ designated then 2 else 0) ≤ dist i := by
    intro i
    by_cases hi : i ∈ designated
    · simpa [hi] using bonus i hi
    · simpa [hi] using basic i
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simpa [Finset.sum_add_distrib, mul_comm] using hsum

/-- This is the exact mark-budget identity once the two separately stated
strand-telescoping and control-incidence counting interfaces are supplied. -/
theorem metric_budget {E : Type*} [Fintype E] (alpha : E → ℤ) (q : E → ℕ)
    (N M gF : ℕ)
    (strand_sum : ∑ e, alpha e = (N : ℤ) * (M + 1))
    (port_count : ∑ e, q e = 2 * gF) :
    (∑ e, (alpha e + 2 * (q e : ℤ))) =
      (N : ℤ) * (M + 1) + 4 * gF := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : (∑ e, (q e : ℤ)) = 2 * gF := by exact_mod_cast port_count
  rw [strand_sum, h]
  ring

/-- A positive finite sum has a positive summand; this is the numerical part
of choosing a connected component with a strict metric surplus. -/
theorem positive_component {C : Type*} [Fintype C] (H Q : C → ℝ)
    (h : (∑ c, Q c) < ∑ c, H c) : ∃ c, Q c < H c := by
  by_contra hn
  push Not at hn
  exact (not_le_of_gt h) (Finset.sum_le_sum fun c _ => hn c)

theorem strict_rate_from_certificate (r Q H : ℝ)
    (hH : 0 < H) (hQH : Q < H) (hdual : r * H ≤ Q) : r < 1 := by
  nlinarith

theorem strict_candidate_rate (r : ℝ) (N M k gF : ℕ)
    (hgap : 2 * gF < k)
    (hdual : r * ((N : ℝ) * (M + 1) + 2 * k) ≤
      (N : ℝ) * (M + 1) + 4 * gF) : r < 1 := by
  have hg : (2 : ℝ) * gF < k := by exact_mod_cast hgap
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hk : (0 : ℝ) < k := by nlinarith [Nat.cast_nonneg (α := ℝ) gF]
  apply strict_rate_from_certificate r
    ((N : ℝ) * (M + 1) + 4 * gF) ((N : ℝ) * (M + 1) + 2 * k)
  · positivity
  · linarith
  · exact hdual

/-- Integer slack, rather than a floating approximation, gives an explicit
finite block count which strictly exceeds the routing certificate ratio. -/
theorem finite_block_separation (Q H D : ℕ) (hQ : 0 < Q) (hgap : Q < H) :
    (Q : ℝ) / H <
      ((D * Q + 1 : ℕ) : ℝ) / (((D * Q + 1 : ℕ) : ℝ) + D) := by
  have hH : (0 : ℝ) < H := by exact_mod_cast (lt_trans hQ hgap)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hslack : (Q : ℝ) + 1 ≤ H := by exact_mod_cast hgap
  have hB : (0 : ℝ) < ((D * Q + 1 : ℕ) : ℝ) := by positivity
  apply (div_lt_div_iff₀ hH (by positivity)).2
  push_cast
  nlinarith [mul_nonneg hD0 hQ0]

/-- Pure accounting under uniform two-fold subdivision. The graph-theoretic
path suppression and pipeline constructions must still be supplied. -/
theorem doubled_ratio (Q H : ℝ) : (2 * Q) / (2 * H) = Q / H := by
  ring_nf

end FiniteAccounting

section AssembledConditionalCertificate

/-- Actual arbitrary fractional routing is strictly below one, conditional on
the exact, visible geometric and counting interfaces. This theorem does not
assert that the candidate circuit has yet supplied those interfaces.

The hypotheses that remain to be instantiated are the strand sum, port count,
and physical projection of every forward route. The deleted-distance premise
is a condition on physical undirected walks, never an assumed wire distance.
-/
theorem conditional_wire_routing_bound
    {WV WE PV PE I : Type*} [Fintype WE] [DecidableEq WE]
    [Fintype I] [DecidableEq I]
    (wt wh : WE → WV) (pt ph : PE → PV)
    (source sink : I → WV) (physicalSource physicalSink : I → PV)
    (tau : WV → ℤ) (q : WE → ℕ) (cut : PE → ℕ)
    (designated : Finset I) (M L b gF : ℕ)
    (temporal : ∀ e, tau (wt e) < tau (wh e))
    (source_time : ∀ i, tau (source i) = 0)
    (sink_time : ∀ i, tau (sink i) = (M : ℤ) + 1)
    (strand_sum : (∑ e, (tau (wh e) - tau (wt e))) =
      (Fintype.card I : ℤ) * (M + 1))
    (port_count : ∑ e, q e = 2 * gF)
    (deleted_distance : ∀ i ∈ designated,
      ∀ p : UWalk pt ph (physicalSource i) (physicalSink i),
      p.marks cut = 0 → b ≤ p.hops)
    (hop_gap : 2 * L < b)
    (projection : ∀ i ∈ designated,
      ∀ p : UWalk wt wh (source i) (sink i), p.IsForward →
      ∃ projected : UWalk pt ph (physicalSource i) (physicalSink i),
        projected.hops ≤ 2 * L ∧ projected.marks cut = p.marks q)
    (P : I → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk wt wh (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * ((Fintype.card I : ℝ) * (M + 1) + 2 * designated.card) ≤
      (Fintype.card I : ℝ) * (M + 1) + 4 * gF := by
  let ell : WE → ℤ := fun e => tau (wh e) - tau (wt e) + 2 * (q e : ℤ)
  let dist : I → ℝ := fun i => (M : ℝ) + 1 + if i ∈ designated then 2 else 0
  have ell_nonneg : ∀ e, 0 ≤ ell e := by
    intro e
    dsimp [ell]
    have ht := temporal e
    have hq : (0 : ℤ) ≤ q e := by exact_mod_cast Nat.zero_le (q e)
    omega
  have dist_nonneg : ∀ i, 0 ≤ dist i := by
    intro i
    dsimp [dist]
    split_ifs <;> positivity
  have path_lower : ∀ i p, dist i ≤ ((route i p).length ell : ℝ) := by
    intro i p
    by_cases hi : i ∈ designated
    · have h := designated_walk_lower tau temporal q cut b L
        (deleted_distance i hi) hop_gap (projection i hi) (route i p)
      rw [source_time, sink_time] at h
      simp only [sub_zero] at h
      change (M : ℤ) + 1 + 2 ≤ (route i p).length ell at h
      have hr : (M : ℝ) + 1 + 2 ≤ ((route i p).length ell : ℝ) := by
        exact_mod_cast h
      simpa [dist, hi] using hr
    · have h := (route i p).temporal_length_lower tau temporal q
      rw [source_time, sink_time] at h
      simp only [sub_zero] at h
      change (M : ℤ) + 1 ≤ (route i p).length ell at h
      have hr : (M : ℝ) + 1 ≤ ((route i p).length ell : ℝ) := by
        exact_mod_cast h
      simpa [dist, hi] using hr
  have hdual := undirected_fractional_duality wt wh source sink P route flow ell
    (fun _ => 1) dist r flow_nonneg ell_nonneg dist_nonneg demand path_lower shared_capacity
  have hH : (∑ i, dist i) =
      (Fintype.card I : ℝ) * (M + 1) + 2 * designated.card := by
    simp [dist, Finset.sum_add_distrib, mul_comm, mul_add]
  have hQ : (∑ e, (ell e : ℝ)) =
      (Fintype.card I : ℝ) * (M + 1) + 4 * gF := by
    have hz := metric_budget (fun e => tau (wh e) - tau (wt e)) q
      (Fintype.card I) M gF strand_sum port_count
    exact_mod_cast hz
  simp only [mul_one, hH, hQ] at hdual
  exact hdual

/-- Strict-rate corollary of the explicit H/Q certificate. -/
theorem conditional_wire_routing_strict
    {WV WE PV PE I : Type*} [Fintype WE] [DecidableEq WE]
    [Fintype I] [DecidableEq I]
    (wt wh : WE → WV) (pt ph : PE → PV)
    (source sink : I → WV) (physicalSource physicalSink : I → PV)
    (tau : WV → ℤ) (q : WE → ℕ) (cut : PE → ℕ)
    (designated : Finset I) (M L b gF : ℕ)
    (temporal : ∀ e, tau (wt e) < tau (wh e))
    (source_time : ∀ i, tau (source i) = 0)
    (sink_time : ∀ i, tau (sink i) = (M : ℤ) + 1)
    (strand_sum : (∑ e, (tau (wh e) - tau (wt e))) =
      (Fintype.card I : ℤ) * (M + 1))
    (port_count : ∑ e, q e = 2 * gF)
    (deleted_distance : ∀ i ∈ designated,
      ∀ p : UWalk pt ph (physicalSource i) (physicalSink i),
      p.marks cut = 0 → b ≤ p.hops)
    (hop_gap : 2 * L < b)
    (projection : ∀ i ∈ designated,
      ∀ p : UWalk wt wh (source i) (sink i), p.IsForward →
      ∃ projected : UWalk pt ph (physicalSource i) (physicalSink i),
        projected.hops ≤ 2 * L ∧ projected.marks cut = p.marks q)
    (strict_gap : 2 * gF < designated.card)
    (P : I → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk wt wh (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) : r < 1 := by
  apply strict_candidate_rate r (Fintype.card I) M designated.card gF strict_gap
  exact conditional_wire_routing_bound wt wh pt ph source sink physicalSource physicalSink
    tau q cut designated M L b gF temporal source_time sink_time strand_sum port_count
    deleted_distance hop_gap projection P route flow r flow_nonneg demand shared_capacity

end AssembledConditionalCertificate

section ConcreteWireBudget

open LiLi.WireNetwork

variable {N M : ℕ} (C : Circuit N M)

/-- Temporal lengths of the *constructed* wire edges telescope on each actual
register strand. This is not a supplied strand-sum hypothesis. -/
theorem concrete_strand_sum (r : Fin N) :
    (∑ i : Fin ((C.uses r).card + 1),
      ((C.time (C.head ⟨r, i⟩) : ℤ) - C.time (C.tail ⟨r, i⟩))) = (M : ℤ) + 1 := by
  rw [Finset.sum_sub_distrib]
  have hhead : (∑ i : Fin ((C.uses r).card + 1), (C.time (C.head ⟨r, i⟩) : ℤ)) =
      (∑ i : Fin (C.uses r).card, ((C.occurrence r i).val + 1 : ℤ)) + (M + 1) := by
    rw [Fin.sum_univ_castSucc]
    simp [Circuit.head, Circuit.time, Circuit.gate, Circuit.output]
  have htail : (∑ i : Fin ((C.uses r).card + 1), (C.time (C.tail ⟨r, i⟩) : ℤ)) =
      ∑ i : Fin (C.uses r).card, ((C.occurrence r i).val + 1 : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp [Circuit.tail, Circuit.time, Circuit.gate, Circuit.input]
  rw [hhead, htail]
  ring

/-- The exact total temporal budget for the constructed edge-labelled graph. -/
theorem concrete_temporal_sum :
    (∑ e : C.Edge, ((C.time (C.head e) : ℤ) - C.time (C.tail e))) =
      (N : ℤ) * (M + 1) := by
  rw [Fintype.sum_sigma]
  simp_rw [concrete_strand_sum]
  simp

/-- Mark both control ports of each selected gate, counting incidence
multiplicity and preserving parallel wire identities. -/
noncomputable def wireControlMarks (selected : Finset (Fin M)) (e : C.Edge) : ℕ :=
  ∑ g : selected,
    ((if C.incoming g.1 (C.control g.1) (C.control_mem_uses g.1) = e then 1 else 0) +
     (if C.outgoing g.1 (C.control g.1) (C.control_mem_uses g.1) = e then 1 else 0))

theorem concrete_control_port_count (selected : Finset (Fin M)) :
    (∑ e : C.Edge, wireControlMarks C selected e) = 2 * selected.card := by
  have h := control_port_count
    (fun g : selected => C.incoming g.1 (C.control g.1) (C.control_mem_uses g.1))
    (fun g : selected => C.outgoing g.1 (C.control g.1) (C.control_mem_uses g.1))
  simpa [wireControlMarks] using h

theorem concrete_metric_budget (selected : Finset (Fin M)) :
    (∑ e : C.Edge,
      ((C.time (C.head e) : ℤ) - C.time (C.tail e) +
        2 * (wireControlMarks C selected e : ℤ))) =
      (N : ℤ) * (M + 1) + 4 * selected.card := by
  exact metric_budget (fun e => (C.time (C.head e) : ℤ) - C.time (C.tail e))
    (wireControlMarks C selected) N M selected.card
    (concrete_temporal_sum C) (concrete_control_port_count C selected)

/-- The temporal metric is strictly positive on every constructed wire. -/
theorem concrete_metric_positive (selected : Finset (Fin M)) (e : C.Edge) :
    0 < (C.time (C.head e) : ℤ) - C.time (C.tail e) +
      2 * (wireControlMarks C selected e : ℤ) := by
  have ht : (C.time (C.tail e) : ℤ) < C.time (C.head e) := by
    exact_mod_cast C.temporal_edge e
  have hq : (0 : ℤ) ≤ wireControlMarks C selected e := by exact_mod_cast Nat.zero_le _
  omega

theorem concrete_walk_baseline (selected : Finset (Fin M)) (a z : Fin N)
    (p : UWalk C.tail C.head (C.input a) (C.output z)) :
    (M : ℤ) + 1 ≤ p.length (fun e =>
      (C.time (C.head e) : ℤ) - C.time (C.tail e) +
        2 * (wireControlMarks C selected e : ℤ)) := by
  have h := p.temporal_length_lower (fun v => (C.time v : ℤ))
    (fun e => by exact_mod_cast C.temporal_edge e) (wireControlMarks C selected)
  simpa using h

theorem concrete_backward_bonus (selected : Finset (Fin M)) (a z : Fin N)
    (p : UWalk C.tail C.head (C.input a) (C.output z)) (hp : ¬ p.IsForward) :
    (M : ℤ) + 3 ≤ p.length (fun e =>
      (C.time (C.head e) : ℤ) - C.time (C.tail e) +
        2 * (wireControlMarks C selected e : ℤ)) := by
  have h := p.backward_length_bonus (fun v => (C.time v : ℤ))
    (fun e => by exact_mod_cast C.temporal_edge e) (wireControlMarks C selected) hp
  simpa [add_assoc] using h

/-- No forward walk can join two distinct gates in one contiguous,
register-disjoint cross layer. This theorem uses the actual constructed
wire incidence, rather than assuming a property of an abstract visit list.
The interval condition explicitly excludes interposed local gates. -/
theorem concrete_no_forward_same_layer {A : Type*}
    (layer : Fin M → Option A)
    (contiguous : ∀ q j q' a, q ≤ j → j ≤ q' →
      layer q = some a → layer q' = some a → layer j = some a)
    (disjoint : ∀ q q' a, q ≠ q' → layer q = some a → layer q' = some a →
      ∀ r, ¬ ((C.control q = r ∨ C.target q = r) ∧
        (C.control q' = r ∨ C.target q' = r)))
    (q q' : Fin M) (a : A) (hne : q ≠ q')
    (hq : layer q = some a) (hq' : layer q' = some a)
    (p : UWalk C.tail C.head (C.gate q) (C.gate q')) : ¬ p.IsForward := by
  intro hp
  have hvertices : C.gate q ≠ C.gate q' := by
    intro h
    exact hne (Sum.inl.inj h)
  obtain ⟨e, he, rest, hrest⟩ := p.first_forward_edge hp hvertices
  have hupper := rest.forward_time_le (fun v => (C.time v : ℤ))
    (fun e => by exact_mod_cast C.temporal_edge e) hrest
  have hupperNat : C.time (C.head e) ≤ C.time (C.gate q') := by exact_mod_cast hupper
  have hstrict := C.temporal_edge e
  rw [he] at hstrict
  have hgate : ∃ j, C.head e = C.gate j := by
    cases hh : C.head e with
    | inl j => exact ⟨j, rfl⟩
    | inr x =>
      rcases x with ⟨r, b⟩
      cases b with
      | false => exact False.elim (C.head_ne_input e r hh)
      | true =>
        rw [hh] at hupperNat
        simp only [Circuit.time, Circuit.gate] at hupperNat
        have := q'.isLt
        omega
  obtain ⟨j, hj⟩ := hgate
  rw [hj] at hstrict hupperNat
  simp only [Circuit.time_gate] at hstrict hupperNat
  have hqj : q < j := by exact Nat.lt_of_add_lt_add_right hstrict
  have hjq' : j ≤ q' := by exact Nat.le_of_add_le_add_right hupperNat
  have hjlayer := contiguous q j q' a (le_of_lt hqj) hjq' hq hq'
  exact disjoint q j a (ne_of_lt hqj) hq hjlayer e.1
    ⟨C.tail_gate_touches e q he, C.head_gate_touches e j hj⟩

variable {PV PE : Type*} {pt ph : PE → PV}

def vertexHost (host : Fin N → PV) : C.Vertex → PV
  | Sum.inl g => host (C.target g)
  | Sum.inr (r, _) => host r

def Compatible : C.Vertex → Fin N → Prop
  | Sum.inl g, r => C.control g = r ∨ C.target g = r
  | Sum.inr (r', _), r => r' = r

theorem tail_compatible (e : C.Edge) : Compatible C (C.tail e) e.1 := by
  cases ht : C.tail e with
  | inl g => exact C.tail_gate_touches e g ht
  | inr x =>
    rcases x with ⟨r, b⟩
    cases b with
    | false => exact ((C.tail_eq_input_iff e r).mp ht).1.symm
    | true => exact False.elim (C.tail_ne_output e r ht)

theorem head_compatible (e : C.Edge) : Compatible C (C.head e) e.1 := by
  cases ht : C.head e with
  | inl g => exact C.head_gate_touches e g ht
  | inr x =>
    rcases x with ⟨r, b⟩
    cases b with
    | false => exact False.elim (C.head_ne_input e r ht)
    | true => exact ((C.head_eq_output_iff e r).mp ht).1.symm

noncomputable def gatePort (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (g : Fin M) (r : Fin N) (h : C.control g = r ∨ C.target g = r) :
    UWalk pt ph (host r) (host (C.target g)) := by
  classical
  by_cases hc : C.control g = r
  · subst r
    exact gatePath g
  · have ht := h.resolve_left hc
    subst r
    exact .nil _

noncomputable def vertexPort (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g))) :
    (v : C.Vertex) → (r : Fin N) → Compatible C v r →
      UWalk pt ph (host r) (vertexHost C host v)
  | Sum.inl g, r, h => gatePort C host gatePath g r h
  | Sum.inr (r', b), r, h => by
      change r' = r at h
      subst r'
      exact .nil _

noncomputable def wireProjection (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (e : C.Edge) :
    UWalk pt ph (vertexHost C host (C.tail e)) (vertexHost C host (C.head e)) :=
  (vertexPort C host gatePath (C.tail e) e.1 (tail_compatible C e)).reverse.append
    (vertexPort C host gatePath (C.head e) e.1 (head_compatible C e))

def portCost (cost : Fin M → ℕ) : C.Vertex → Fin N → ℕ
  | Sum.inl g, r => if C.control g = r then cost g else 0
  | Sum.inr _, _ => 0

theorem gatePort_marks (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (cut : PE → ℕ) (g : Fin M) (r : Fin N)
    (h : C.control g = r ∨ C.target g = r) :
    (gatePort C host gatePath g r h).marks cut =
      if C.control g = r then (gatePath g).marks cut else 0 := by
  classical
  by_cases hc : C.control g = r
  · subst r
    simp [gatePort]
  · have ht := h.resolve_left hc
    subst r
    simp [gatePort, hc, UWalk.marks]

theorem gatePort_hops (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (g : Fin M) (r : Fin N)
    (h : C.control g = r ∨ C.target g = r) :
    (gatePort C host gatePath g r h).hops =
      if C.control g = r then (gatePath g).hops else 0 := by
  classical
  by_cases hc : C.control g = r
  · subst r
    simp [gatePort]
  · have ht := h.resolve_left hc
    subst r
    simp [gatePort, hc, UWalk.hops]

theorem vertexPort_marks (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (cut : PE → ℕ) (v : C.Vertex) (r : Fin N) (h : Compatible C v r) :
    (vertexPort C host gatePath v r h).marks cut =
      portCost C (fun g => (gatePath g).marks cut) v r := by
  cases v with
  | inl g => exact gatePort_marks C host gatePath cut g r h
  | inr x =>
    rcases x with ⟨r', b⟩
    change r' = r at h
    subst r'
    rfl

theorem vertexPort_hops (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (v : C.Vertex) (r : Fin N) (h : Compatible C v r) :
    (vertexPort C host gatePath v r h).hops =
      portCost C (fun g => (gatePath g).hops) v r := by
  cases v with
  | inl g => exact gatePort_hops C host gatePath g r h
  | inr x =>
    rcases x with ⟨r', b⟩
    change r' = r at h
    subst r'
    rfl

theorem incoming_control_eq_iff (e : C.Edge) (g : Fin M) :
    C.incoming g (C.control g) (C.control_mem_uses g) = e ↔
      C.head e = C.gate g ∧ C.control g = e.1 := by
  constructor
  · intro h
    rw [← h]
    exact ⟨C.head_incoming g (C.control g) (C.control_mem_uses g), rfl⟩
  · rintro ⟨hh, hr⟩
    have hu : g ∈ C.uses e.1 := by rw [← hr]; exact C.control_mem_uses g
    have h := C.incoming_unique e g hh hu
    simpa [hr] using h.symm

theorem outgoing_control_eq_iff (e : C.Edge) (g : Fin M) :
    C.outgoing g (C.control g) (C.control_mem_uses g) = e ↔
      C.tail e = C.gate g ∧ C.control g = e.1 := by
  constructor
  · intro h
    rw [← h]
    exact ⟨C.tail_outgoing g (C.control g) (C.control_mem_uses g), rfl⟩
  · rintro ⟨hh, hr⟩
    have hu : g ∈ C.uses e.1 := by rw [← hr]; exact C.control_mem_uses g
    have h := C.outgoing_unique e g hh hu
    simpa [hr] using h.symm

theorem incoming_port_mark_sum (selected : Finset (Fin M)) (e : C.Edge) :
    (∑ g : selected,
      (if C.incoming g.1 (C.control g.1) (C.control_mem_uses g.1) = e then 1 else 0 : ℕ)) =
    portCost C (fun g => if g ∈ selected then 1 else 0) (C.head e) e.1 := by
  simp_rw [incoming_control_eq_iff, ite_and]
  rw [Finset.sum_coe_sort selected (fun g => if C.head e = C.gate g then
    (if C.control g = e.1 then 1 else 0 : ℕ) else 0)]
  cases hh : C.head e with
  | inl g =>
    simp only [Circuit.gate, Sum.inl.injEq, portCost]
    rw [Finset.sum_ite_eq]
    split_ifs <;> rfl
  | inr x => simp [Circuit.gate, portCost]

theorem outgoing_port_mark_sum (selected : Finset (Fin M)) (e : C.Edge) :
    (∑ g : selected,
      (if C.outgoing g.1 (C.control g.1) (C.control_mem_uses g.1) = e then 1 else 0 : ℕ)) =
    portCost C (fun g => if g ∈ selected then 1 else 0) (C.tail e) e.1 := by
  simp_rw [outgoing_control_eq_iff, ite_and]
  rw [Finset.sum_coe_sort selected (fun g => if C.tail e = C.gate g then
    (if C.control g = e.1 then 1 else 0 : ℕ) else 0)]
  cases hh : C.tail e with
  | inl g =>
    simp only [Circuit.gate, Sum.inl.injEq, portCost]
    rw [Finset.sum_ite_eq]
    split_ifs <;> rfl
  | inr x => simp [Circuit.gate, portCost]

theorem wireControlMarks_eq_ports (selected : Finset (Fin M)) (e : C.Edge) :
    wireControlMarks C selected e =
      portCost C (fun g => if g ∈ selected then 1 else 0) (C.tail e) e.1 +
      portCost C (fun g => if g ∈ selected then 1 else 0) (C.head e) e.1 := by
  unfold wireControlMarks
  rw [Finset.sum_add_distrib, incoming_port_mark_sum, outgoing_port_mark_sum]
  exact Nat.add_comm _ _

theorem wireProjection_marks (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (cut : PE → ℕ) (selected : Finset (Fin M))
    (gate_mark : ∀ g, (gatePath g).marks cut = if g ∈ selected then 1 else 0)
    (e : C.Edge) :
    (wireProjection C host gatePath e).marks cut = wireControlMarks C selected e := by
  simp only [wireProjection, UWalk.marks_append, UWalk.marks_reverse, vertexPort_marks]
  simp_rw [gate_mark]
  exact (wireControlMarks_eq_ports C selected e).symm

theorem wireProjection_hops (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g))) (e : C.Edge) :
    (wireProjection C host gatePath e).hops =
      portCost C (fun g => (gatePath g).hops) (C.tail e) e.1 +
      portCost C (fun g => (gatePath g).hops) (C.head e) e.1 := by
  simp only [wireProjection, UWalk.hops_append, UWalk.hops_reverse, vertexPort_hops]

/-- Chronological layer phases: cross layer `l` has phase `2*l+1`, and
local gates between layers have even phases. This makes the layer interface
local and prevents hiding the desired path-length bound in a hypothesis. -/
def phaseTime (phase : Fin M → ℕ) (L : ℕ) : C.Vertex → ℕ
  | Sum.inl g => phase g
  | Sum.inr (_, false) => 0
  | Sum.inr (_, true) => 2 * L

theorem wire_phase_mono (phase : Fin M → ℕ) (L : ℕ)
    (phase_mono : Monotone phase) (phase_bound : ∀ g, phase g ≤ 2 * L) (e : C.Edge) :
    phaseTime C phase L (C.tail e) ≤ phaseTime C phase L (C.head e) := by
  have ht := C.temporal_edge e
  cases htail : C.tail e with
  | inl g =>
    cases hhead : C.head e with
    | inl g' =>
      have hgg' : g ≤ g' := by
        rw [htail, hhead] at ht
        simp only [Circuit.time] at ht
        change g.val ≤ g'.val
        omega
      exact phase_mono hgg'
    | inr x =>
      rcases x with ⟨r,b⟩
      cases b with
      | false => exact False.elim (C.head_ne_input e r hhead)
      | true => exact phase_bound g
  | inr x =>
    rcases x with ⟨r,b⟩
    cases b with
    | false => exact Nat.zero_le _
    | true => exact False.elim (C.tail_ne_output e r htail)

theorem odd_phase_is_gate (phase : Fin M → ℕ) (L : ℕ) (v : C.Vertex)
    (hodd : phaseTime C phase L v % 2 = 1) : ∃ g, v = C.gate g := by
  cases v with
  | inl g => exact ⟨g,rfl⟩
  | inr x =>
    rcases x with ⟨r,b⟩
    cases b <;> simp [phaseTime] at hodd

theorem wire_equal_phase_not_odd (phase : Fin M → ℕ) (L : ℕ)
    (disjoint : ∀ g g', g ≠ g' → phase g = phase g' → phase g % 2 = 1 →
      ∀ r, ¬ ((C.control g = r ∨ C.target g = r) ∧
        (C.control g' = r ∨ C.target g' = r)))
    (e : C.Edge)
    (heq : phaseTime C phase L (C.tail e) = phaseTime C phase L (C.head e)) :
    phaseTime C phase L (C.tail e) % 2 ≠ 1 := by
  intro hodd
  obtain ⟨g, hg⟩ := odd_phase_is_gate C phase L (C.tail e) hodd
  have hodd' : phaseTime C phase L (C.head e) % 2 = 1 := by rw [← heq]; exact hodd
  obtain ⟨g', hg'⟩ := odd_phase_is_gate C phase L (C.head e) hodd'
  have hne : g ≠ g' := by
    intro h
    apply C.loop_free e
    rw [hg,hg',h]
  have hphase : phase g = phase g' := by simpa [hg,hg',phaseTime,Circuit.gate] using heq
  have hgodd : phase g % 2 = 1 := by simpa [hg,phaseTime,Circuit.gate] using hodd
  exact disjoint g g' hne hphase hgodd e.1
    ⟨C.tail_gate_touches e g hg, C.head_gate_touches e g' hg'⟩

theorem portCost_le_one (cost : Fin M → ℕ) (cost_bound : ∀ g, cost g ≤ 1)
    (v : C.Vertex) (r : Fin N) : portCost C cost v r ≤ 1 := by
  cases v with
  | inl g => dsimp [portCost]; split_ifs; exact cost_bound g; omega
  | inr x => exact Nat.zero_le _

theorem positive_port_odd (phase cost : Fin M → ℕ) (L : ℕ)
    (cost_odd : ∀ g, 0 < cost g → phase g % 2 = 1)
    (v : C.Vertex) (r : Fin N) (hp : 0 < portCost C cost v r) :
    phaseTime C phase L v % 2 = 1 := by
  cases v with
  | inl g =>
    dsimp [portCost] at hp
    split_ifs at hp
    · exact cost_odd g hp
    · omega
  | inr x => simp [portCost] at hp

theorem wireControlMarks_le_two (selected : Finset (Fin M)) (e : C.Edge) :
    wireControlMarks C selected e ≤ 2 := by
  rw [wireControlMarks_eq_ports]
  have hb : ∀ g : Fin M, (if g ∈ selected then 1 else 0 : ℕ) ≤ 1 := by
    intro g
    split_ifs <;> omega
  have ht := portCost_le_one C _ hb (C.tail e) e.1
  have hh := portCost_le_one C _ hb (C.head e) e.1
  omega

theorem phase_port_arithmetic (a b x y : ℕ)
    (hab : a ≤ b) (hx : x ≤ 1) (hy : y ≤ 1)
    (hxodd : 0 < x → a % 2 = 1) (hyodd : 0 < y → b % 2 = 1)
    (heq : a = b → a % 2 ≠ 1) : x + y + a ≤ b := by
  by_cases hxp : 0 < x <;> by_cases hyp : 0 < y
  · have ha := hxodd hxp
    have hb := hyodd hyp
    have hne : a ≠ b := by intro h; exact heq h ha
    omega
  · have ha := hxodd hxp
    have hne : a ≠ b := by intro h; exact heq h ha
    omega
  · have hb := hyodd hyp
    have hne : a ≠ b := by intro h; apply heq h; simpa [h] using hb
    omega
  · omega

theorem wireProjection_hops_le_phase (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (phase : Fin M → ℕ) (L : ℕ)
    (phase_mono : Monotone phase) (phase_bound : ∀ g, phase g ≤ 2 * L)
    (gate_hops : ∀ g, (gatePath g).hops ≤ 1)
    (cross_odd : ∀ g, 0 < (gatePath g).hops → phase g % 2 = 1)
    (disjoint : ∀ g g', g ≠ g' → phase g = phase g' → phase g % 2 = 1 →
      ∀ r, ¬ ((C.control g = r ∨ C.target g = r) ∧
        (C.control g' = r ∨ C.target g' = r)))
    (e : C.Edge) :
    ((wireProjection C host gatePath e).hops : ℤ) ≤
      (phaseTime C phase L (C.head e) : ℤ) - phaseTime C phase L (C.tail e) := by
  rw [wireProjection_hops]
  have hn := phase_port_arithmetic
    (phaseTime C phase L (C.tail e)) (phaseTime C phase L (C.head e))
    (portCost C (fun g => (gatePath g).hops) (C.tail e) e.1)
    (portCost C (fun g => (gatePath g).hops) (C.head e) e.1)
    (wire_phase_mono C phase L phase_mono phase_bound e)
    (portCost_le_one C _ gate_hops _ _) (portCost_le_one C _ gate_hops _ _)
    (positive_port_odd C phase _ L cross_odd _ _)
    (positive_port_odd C phase _ L cross_odd _ _)
    (wire_equal_phase_not_odd C phase L disjoint e)
  omega

/-- The projection required by the routing certificate is now *constructed*
from local physical gate walks and a contiguous register-disjoint phase
schedule. Its cut-mark equality and 2L hop bound are proved. The schedule and
local gate paths must be instantiated by the circuit compiler. -/
theorem concrete_forward_projection (host : Fin N → PV)
    (gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g)))
    (cut : PE → ℕ) (selected : Finset (Fin M))
    (gate_mark : ∀ g, (gatePath g).marks cut = if g ∈ selected then 1 else 0)
    (phase : Fin M → ℕ) (L : ℕ)
    (phase_mono : Monotone phase) (phase_bound : ∀ g, phase g ≤ 2 * L)
    (gate_hops : ∀ g, (gatePath g).hops ≤ 1)
    (cross_odd : ∀ g, 0 < (gatePath g).hops → phase g % 2 = 1)
    (disjoint : ∀ g g', g ≠ g' → phase g = phase g' → phase g % 2 = 1 →
      ∀ r, ¬ ((C.control g = r ∨ C.target g = r) ∧
        (C.control g' = r ∨ C.target g' = r)))
    (a z : Fin N) (p : UWalk C.tail C.head (C.input a) (C.output z)) (hp : p.IsForward) :
    ∃ projected : UWalk pt ph (host a) (host z),
      projected.hops ≤ 2 * L ∧ projected.marks cut = p.marks (wireControlMarks C selected) := by
  let projected := p.mapWalk (vertexHost C host) (wireProjection C host gatePath)
  refine ⟨projected, ?_, ?_⟩
  · have h := p.forward_map_hops_le (vertexHost C host) (wireProjection C host gatePath)
      (fun v => (phaseTime C phase L v : ℤ))
      (wireProjection_hops_le_phase C host gatePath phase L phase_mono phase_bound
        gate_hops cross_odd disjoint) hp
    have h' : (projected.hops : ℤ) ≤ 2 * (L : ℤ) := by
      simpa [projected, phaseTime, Circuit.input, Circuit.output] using h
    exact_mod_cast h'
  · change (p.mapWalk (vertexHost C host) (wireProjection C host gatePath)).marks cut = _
    rw [UWalk.mapWalk_marks]
    simp_rw [wireProjection_marks C host gatePath cut selected gate_mark]

/-- Local physical and layer data for an actual wire circuit. There is no
wire-path distance, routing bound, global projection, or target conclusion in
this structure. Monotone phase labels with cross gates at odd phases encode
contiguous cross layers and exclude intervening register mixing. -/
structure LayeredPhysicalRealization (host : Fin N → PV) (cut : PE → ℕ)
    (selected : Finset (Fin M)) (L : ℕ) where
  gatePath : ∀ g, UWalk pt ph (host (C.control g)) (host (C.target g))
  gate_mark : ∀ g, (gatePath g).marks cut = if g ∈ selected then 1 else 0
  phase : Fin M → ℕ
  phase_mono : Monotone phase
  phase_bound : ∀ g, phase g ≤ 2 * L
  gate_hops : ∀ g, (gatePath g).hops ≤ 1
  cross_odd : ∀ g, 0 < (gatePath g).hops → phase g % 2 = 1
  disjoint : ∀ g g', g ≠ g' → phase g = phase g' → phase g % 2 = 1 →
    ∀ r, ¬ ((C.control g = r ∨ C.target g = r) ∧
      (C.control g' = r ∨ C.target g' = r))

/-- The full metric inequality on the actual wire graph, for arbitrary
nonnegative real fractional routes in either direction. Every register,
including workspace registers, appears among the `Fin N` demands.

Only local physical realization, physical deletion distance, and the 2L<b
separation are assumed; the temporal budget, marked-port count, and all
forward/backward wire-path lower bounds are proved in this file. -/
theorem realized_wire_routing_bound (host : Fin N → PV) (cut : PE → ℕ)
    (selected : Finset (Fin M)) (L : ℕ)
    (R : LayeredPhysicalRealization C (pt := pt) (ph := ph) host cut selected L)
    (perm : Equiv.Perm (Fin N)) (designated : Finset (Fin N)) (b : ℕ)
    (deleted_distance : ∀ i ∈ designated,
      ∀ p : UWalk pt ph (host i) (host (perm i)), p.marks cut = 0 → b ≤ p.hops)
    (hop_gap : 2 * L < b)
    (P : Fin N → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk C.tail C.head (C.input i) (C.output (perm i)))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * ((N : ℝ) * (M + 1) + 2 * designated.card) ≤
      (N : ℝ) * (M + 1) + 4 * selected.card := by
  have h := conditional_wire_routing_bound C.tail C.head pt ph C.input
    (fun i => C.output (perm i)) host (fun i => host (perm i))
    (fun v => (C.time v : ℤ)) (wireControlMarks C selected) cut
    designated M L b selected.card
    (fun e => by exact_mod_cast C.temporal_edge e)
    (fun i => by simp) (fun i => by simp)
    (by simpa using concrete_temporal_sum C)
    (concrete_control_port_count C selected)
    deleted_distance hop_gap
    (fun i _ p hp => concrete_forward_projection C host R.gatePath cut selected R.gate_mark
      R.phase L R.phase_mono R.phase_bound R.gate_hops R.cross_odd R.disjoint i (perm i) p hp)
    P route flow r flow_nonneg demand shared_capacity
  simpa using h

/-- Strict-rate corollary of the realized concrete H/Q inequality. -/
theorem realized_wire_routing_strict (host : Fin N → PV) (cut : PE → ℕ)
    (selected : Finset (Fin M)) (L : ℕ)
    (R : LayeredPhysicalRealization C (pt := pt) (ph := ph) host cut selected L)
    (perm : Equiv.Perm (Fin N)) (designated : Finset (Fin N)) (b : ℕ)
    (deleted_distance : ∀ i ∈ designated,
      ∀ p : UWalk pt ph (host i) (host (perm i)), p.marks cut = 0 → b ≤ p.hops)
    (hop_gap : 2 * L < b) (strict_gap : 2 * selected.card < designated.card)
    (P : Fin N → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk C.tail C.head (C.input i) (C.output (perm i)))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) : r < 1 := by
  apply strict_candidate_rate r N M designated.card selected.card strict_gap
  exact realized_wire_routing_bound C host cut selected L R perm designated b
    deleted_distance hop_gap P route flow r flow_nonneg demand shared_capacity

end ConcreteWireBudget

#print axioms fractional_weak_duality
#print axioms UWalk.temporal_telescope
#print axioms UWalk.backward_length_bonus
#print axioms UWalk.length_eq_usage
#print axioms designated_walk_lower
#print axioms distinct_layer_visits
#print axioms control_port_count
#print axioms all_demand_lower
#print axioms finite_block_separation
#print axioms conditional_wire_routing_strict
#print axioms concrete_temporal_sum
#print axioms concrete_metric_budget
#print axioms concrete_no_forward_same_layer
#print axioms wireProjection_marks
#print axioms concrete_forward_projection
#print axioms realized_wire_routing_bound
#print axioms realized_wire_routing_strict

end LiLi.RoutingMetric
