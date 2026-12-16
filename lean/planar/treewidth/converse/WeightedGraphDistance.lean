import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FractionalRouting.GraphMetric

open SimpleGraph
open scoped BigOperators
variable {V : Type*} {G : SimpleGraph V} {a b c : V}
abbrev Link (G : SimpleGraph V) := G.edgeSet

/-- Both directions of one dart use the same physical link. -/
def linkOf (d : G.Dart) : Link G := ⟨d.edge,d.edge_mem⟩

@[simp] theorem linkOf_reverse (d : G.Dart) : linkOf d.symm = linkOf d :=
  Subtype.ext d.edge_symm

def walkEdges (p : G.Walk a b) : List (Link G) := p.darts.map linkOf

def WalkCost (w : Link G → Nat) (p : G.Walk a b) : Nat :=
  ((walkEdges p).map w).sum

@[simp] theorem cost_nil (w : Link G → Nat) (a : V) :
    WalkCost w (SimpleGraph.Walk.nil : G.Walk a a) = 0 := rfl

@[simp] theorem cost_cons (w : Link G → Nat) (h : G.Adj a b) (p : G.Walk b c) :
    WalkCost w (.cons h p) = w (linkOf (⟨(a,b),h⟩ : G.Dart)) + WalkCost w p := rfl

@[simp] theorem cost_append (w : Link G → Nat) (p : G.Walk a b) (q : G.Walk b c) :
    WalkCost w (p.append q) = WalkCost w p + WalkCost w q := by
  simp [WalkCost, walkEdges]

@[simp] theorem cost_reverse (w : Link G → Nat) (p : G.Walk a b) :
    WalkCost w p.reverse = WalkCost w p := by
  simp [WalkCost,walkEdges,Function.comp_def]

theorem cost_scale (w : Link G → Nat) (m : Nat) (p : G.Walk a b) :
    WalkCost (fun e => m * w e) p = m * WalkCost w p := by
  induction p with
  | nil => simp
  | cons h p ih => rw [cost_cons,cost_cons,ih,Nat.mul_add]

private theorem nonempty_cost (w : Link G → Nat) (h : G.Reachable a b) :
    ∃ n : Nat, ∃ p : G.Walk a b, WalkCost w p = n := by
  rcases h with ⟨p⟩
  exact ⟨WalkCost w p,p,rfl⟩

/-- Weighted shortest-distance in the original physical supply graph.
    The zero default on disconnected pairs is never used in the connected
    converse. Zero tolls are allowed; the metric can be a pseudometric. -/
noncomputable def distance (G : SimpleGraph V) (w : Link G → Nat) (a b : V) : Nat := by
  classical exact if h : G.Reachable a b then Nat.find (nonempty_cost w h) else 0

theorem shortest_walk (w : Link G → Nat) (h : G.Reachable a b) :
    ∃ p : G.Walk a b, WalkCost w p = distance G w a b := by
  classical
  rw [distance,dite_eq_left h]
  exact Nat.find_spec (nonempty_cost w h)

theorem distance_le_walk (w : Link G → Nat) (p : G.Walk a b) :
    distance G w a b ≤ WalkCost w p := by
  classical
  rw [distance,dite_eq_left p.reachable]
  exact Nat.find_min' (nonempty_cost w p.reachable) ⟨p,rfl⟩

theorem distance_self (w : Link G → Nat) (a : V) : distance G w a a = 0 :=
  Nat.eq_zero_of_le_zero (distance_le_walk w (SimpleGraph.Walk.nil : G.Walk a a))

theorem distance_symm (w : Link G → Nat) (h : G.Connected) (a b : V) :
    distance G w a b = distance G w b a := by
  apply Nat.le_antisymm
  · rcases shortest_walk w (h b a) with ⟨p,hp⟩
    simpa [hp] using distance_le_walk w p.reverse
  · rcases shortest_walk w (h a b) with ⟨p,hp⟩
    simpa [hp] using distance_le_walk w p.reverse

theorem distance_triangle (w : Link G → Nat) (h : G.Connected) (a b c : V) :
    distance G w a c ≤ distance G w a b + distance G w b c := by
  rcases shortest_walk w (h a b) with ⟨p,hp⟩
  rcases shortest_walk w (h b c) with ⟨q,hq⟩
  simpa [hp,hq] using distance_le_walk w (p.append q)

theorem distance_le_link (w : Link G → Nat) (d : G.Dart) :
    distance G w d.fst d.snd ≤ w (linkOf d) := by
  have h := distance_le_walk w (SimpleGraph.Walk.cons d.adj SimpleGraph.Walk.nil)
  simpa only [cost_cons,cost_nil,Nat.add_zero] using h

theorem distance_scale (w : Link G → Nat) (scale : Nat)
    (h : G.Reachable a b) :
    distance G (fun e => scale * w e) a b = scale * distance G w a b := by
  apply Nat.le_antisymm
  · rcases shortest_walk w h with ⟨p,hp⟩
    simpa [cost_scale,hp] using distance_le_walk (fun e => scale*w e) p
  · rcases shortest_walk (fun e => scale*w e) h with ⟨p,hp⟩
    rw [cost_scale] at hp
    rw [← hp]
    exact Nat.mul_le_mul_left scale (distance_le_walk w p)

/-- Splitting a least-toll walk at any of its vertices splits the metric
    distance additively. No geodesic-existence axiom is needed. -/
theorem distance_splits_at_vertex (w : Link G → Nat) (hconn : G.Connected)
    (p : G.Walk a c) (hp : WalkCost w p = distance G w a c)
    (hb : b ∈ p.support) :
    distance G w a b + distance G w b c = distance G w a c := by
  classical
  have hcost : WalkCost w (p.takeUntil b hb) + WalkCost w (p.dropUntil b hb) =
      distance G w a c := by
    rw [← cost_append, p.take_spec hb, hp]
  have h1 := distance_le_walk w (p.takeUntil b hb)
  have h2 := distance_le_walk w (p.dropUntil b hb)
  have h3 := distance_triangle w hconn a b c
  omega

private theorem sum_mono_sublist {x y : List Nat} (h : x.Sublist y) :
    x.sum ≤ y.sum := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

theorem cost_bypass_le (w : Link G → Nat) [DecidableEq V] (p : G.Walk a b) :
    WalkCost w p.bypass ≤ WalkCost w p :=
  sum_mono_sublist ((p.darts_bypass_sublist_darts.map linkOf).map w)

theorem shortest_path (w : Link G → Nat) (h : G.Reachable a b) :
    ∃ p : G.Path a b, WalkCost w p.val = distance G w a b := by
  classical
  rcases shortest_walk w h with ⟨p,hp⟩
  refine ⟨p.toPath, Nat.le_antisymm ?_ (distance_le_walk w p.toPath.val)⟩
  exact (cost_bypass_le w p).trans (le_of_eq hp)

/-- A geodesic made of actual graph edges, with additive distance through
    every vertex. Used at the separator in the rooted-bag construction. -/
theorem shortest_path_splits_everywhere (w : Link G → Nat) (h : G.Connected) (a b : V) :
    ∃ p : G.Path a b, WalkCost w p.val = distance G w a b ∧
      ∀ x ∈ p.val.support, distance G w a x + distance G w x b = distance G w a b := by
  rcases shortest_path w (h a b) with ⟨p,hp⟩
  exact ⟨p,hp,fun _ hx => distance_splits_at_vertex w h p.val hp hx⟩

/-- Replacing actual edge-tolls by one-step metric distances cannot increase
    the costs on any walk. On an actual geodesic it preserves the total. -/
theorem walk_metric_cost_le (w : Link G → Nat) (p : G.Walk a b) :
    (p.darts.map fun d => distance G w d.fst d.snd).sum ≤ WalkCost w p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    exact Nat.add_le_add (distance_le_link w (⟨(_, _),h⟩ : G.Dart)) ih

theorem distance_le_walk_metric_cost (w : Link G → Nat) (hconn : G.Connected)
    (p : G.Walk a b) :
    distance G w a b ≤ (p.darts.map fun d => distance G w d.fst d.snd).sum := by
  induction p with
  | nil => rw [distance_self]; exact Nat.le_refl _
  | @cons a j dest hj p ih =>
      have ht := distance_triangle w hconn a j dest
      exact ht.trans (Nat.add_le_add_left ih _)

theorem chosen_geodesic_metric_cost (w : Link G → Nat) (hconn : G.Connected)
    (p : G.Walk a b) (h : WalkCost w p = distance G w a b) :
    (p.darts.map fun d => distance G w d.fst d.snd).sum = distance G w a b :=
  Nat.le_antisymm ((walk_metric_cost_le w p).trans (le_of_eq h))
    (distance_le_walk_metric_cost w hconn p)

end FractionalRouting.GraphMetric

#print axioms FractionalRouting.GraphMetric.shortest_path_splits_everywhere
#print axioms FractionalRouting.GraphMetric.distance_scale

