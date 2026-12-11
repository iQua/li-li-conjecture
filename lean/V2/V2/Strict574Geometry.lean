import InputFamily
import V2.Strict574Checks
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Physical indexed graph behind the canonical strict certificate. Separate
finite reflection statements have explicit axiom audit below; the bridge to
actual simple-graph degree and reachability is proved mathematically. -/

namespace V2.Strict574

open LiLi.InputFamily

set_option maxRecDepth 4000
set_option maxHeartbeats 0

abbrev GeomVertex := Fin witness.n
abbrev GeomCable := Fin witness.edges.size
abbrev GeomName := Fin witness.demands.size

def edgeRecord (e : GeomCable) : V2.Edge := witness.edges[e.val]!
def demandRecord (i : GeomName) : V2.Demand := witness.demands[i.val]!

private theorem goodEndpoints : ∀ e : GeomCable,
    (edgeRecord e).u < witness.n ∧
    (edgeRecord e).v < witness.n ∧ (edgeRecord e).u ≠ (edgeRecord e).v := by
  native_decide

private theorem goodNames : ∀ i : GeomName,
    (demandRecord i).src < witness.n ∧ (demandRecord i).dst < witness.n := by
  native_decide

def tail (e : GeomCable) : GeomVertex := ⟨(edgeRecord e).u, (goodEndpoints e).1⟩
def head (e : GeomCable) : GeomVertex := ⟨(edgeRecord e).v, (goodEndpoints e).2.1⟩
def source (i : GeomName) : GeomVertex := ⟨(demandRecord i).src, (goodNames i).1⟩
def sink (i : GeomName) : GeomVertex := ⟨(demandRecord i).dst, (goodNames i).2⟩

def graph : EdgeGraph GeomVertex GeomCable where
  endpoint e b := if b then head e else tail e
  loopless e h := (goodEndpoints e).2.2 (congrArg Fin.val h)

def simpleGraph : SimpleGraph GeomVertex := graph.deleted ∅

def joins (e : GeomCable) (u v : GeomVertex) : Prop :=
  (tail e = u ∧ head e = v) ∨ (head e = u ∧ tail e = v)

instance joinsDecidable (e : GeomCable) (u v : GeomVertex) : Decidable (joins e u v) :=
  inferInstanceAs (Decidable ((tail e = u ∧ head e = v) ∨ (head e = u ∧ tail e = v)))

theorem adj_iff_joins (u v : GeomVertex) : simpleGraph.Adj u v ↔ ∃ e : GeomCable, joins e u v := by
  simp [simpleGraph, EdgeGraph.deleted, graph, joins]

instance strictDecidableAdj : DecidableRel simpleGraph.Adj :=
  fun u v => decidable_of_iff (∃ e : GeomCable, joins e u v) (adj_iff_joins u v).symm

theorem no_parallel : ∀ e f : GeomCable, joins f (tail e) (head e) → e = f := by
  native_decide

private theorem uniqueJoin {e f : GeomCable} {u v : GeomVertex} (he : joins e u v) (hf : joins f u v) : e = f := by
  apply no_parallel
  obtain he | he := he <;> obtain hf | hf := hf
  · exact Or.inl ⟨hf.1.trans he.1.symm, hf.2.trans he.2.symm⟩
  · exact Or.inr ⟨hf.1.trans he.1.symm, hf.2.trans he.2.symm⟩
  · exact Or.inr ⟨hf.2.trans he.2.symm, hf.1.trans he.1.symm⟩
  · exact Or.inl ⟨hf.2.trans he.2.symm, hf.1.trans he.1.symm⟩

def incident (u : GeomVertex) : Finset GeomCable := Finset.univ.filter fun e => tail e = u ∨ head e = u

def otherEnd (u : GeomVertex) (e : GeomCable) : GeomVertex := if tail e = u then head e else tail e

private theorem incidence_iff (u : GeomVertex) (e : GeomCable) :
    e ∈ incident u ↔ tail e = u ∨ head e = u := by simp [incident]

private theorem portJoined {u : GeomVertex} {e : GeomCable} (he : e ∈ incident u) :
    joins e u (otherEnd u e) := by
  rcases (incidence_iff _ _).1 he with h | h
  · exact Or.inl ⟨h, by simp [otherEnd, h]⟩
  · have hn : tail e ≠ u := fun h' => graph.loopless e (h'.trans h.symm)
    exact Or.inr ⟨h, by simp [otherEnd, hn]⟩

theorem physical_degree (u : GeomVertex) : (incident u).card = simpleGraph.degree u := by
  apply Finset.card_bij (fun e _ => otherEnd u e)
  · intro e he
    exact (SimpleGraph.mem_neighborFinset _ _ _).2 ((adj_iff_joins _ _).2 ⟨e, portJoined he⟩)
  · intro e he f hf h
    have h1 := portJoined he
    have h2 := portJoined hf
    rw [h] at h1
    exact uniqueJoin h1 h2
  · intro v hv
    obtain ⟨e, h⟩ := (adj_iff_joins _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hv)
    rcases h with h | h
    · exact ⟨e, (incidence_iff _ _).2 (Or.inl h.1), by simp [otherEnd, h.1, h.2]⟩
    · have hn : tail e ≠ u := fun h' => graph.loopless e (h'.trans h.1.symm)
      refine ⟨e, (incidence_iff _ _).2 (Or.inr h.1), ?_⟩
      simp only [otherEnd, hn, ↓reduceIte]
      exact h.2

private theorem degreeData : ∀ u : GeomVertex, (incident u).card =
    (if u.val < 84 then 1 else 3) := by native_decide

private def cubicSite : GeomVertex := ⟨84, by decide⟩

theorem exact_vertex_degree (u : GeomVertex) :
    simpleGraph.degree u = (if u.val < 84 then 1 else 3) := by
  rw [← physical_degree, degreeData]

theorem max_degree_eq_three : simpleGraph.maxDegree = 3 := by
  apply Nat.le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro u
    rw [exact_vertex_degree]
    split <;> decide
  · have h := simpleGraph.degree_le_maxDegree cubicSite
    have hsize : ¬ cubicSite.val < 84 := by decide
    simp only [exact_vertex_degree, hsize, ↓reduceIte] at h
    exact h

def terminal (p : GeomName × Bool) : GeomVertex := if p.2 then sink p.1 else source p.1

private theorem terminalData : ∀ u : GeomVertex, (∃ p : GeomName × Bool, terminal p = u) ↔ u.val < 84 := by
  native_decide

private theorem distinctData : ∀ p q : GeomName × Bool, terminal p = terminal q → p = q := by
  native_decide

theorem leaf_iff_named_terminal (u : GeomVertex) :
    simpleGraph.degree u = 1 ↔ ∃ p : GeomName × Bool, terminal p = u := by
  rw [exact_vertex_degree, terminalData]
  split <;> simp [*]

theorem all_terminal_roles_own_distinct_leaves :
    Function.Injective terminal ∧ ∀ p : GeomName × Bool, simpleGraph.degree (terminal p) = 1 := by
  exact ⟨distinctData, fun p => (leaf_iff_named_terminal (terminal p)).2 ⟨p, rfl⟩⟩

private def root : GeomVertex := ⟨0, by decide⟩

private def rank (u : GeomVertex) : Nat :=
  if u = root then 0 else 1 + witness.tree.findIdx (fun x => x.1 == u.val)

private def parentCable (u : GeomVertex) : GeomCable :=
  ⟨((witness.tree.find? (fun x => x.1 == u.val)).getD (0,0)).2 % witness.edges.size,
    Nat.mod_lt _ (by decide)⟩

private def parent (u : GeomVertex) : GeomVertex := otherEnd u (parentCable u)

private theorem parentData : ∀ u : GeomVertex, u ≠ root →
    joins (parentCable u) (parent u) u ∧ rank (parent u) < rank u := by native_decide

theorem graph_connected : simpleGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨root, fun u => ?_⟩
  have h : ∀ d, ∀ v : GeomVertex, rank v = d → simpleGraph.Reachable root v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hd
      by_cases hroot : v = root
      · subst v
        exact SimpleGraph.Reachable.refl root
      · obtain ⟨he, hr⟩ := parentData v hroot
        have reachable := ih (rank (parent v)) (by omega) (parent v) rfl
        have adjacent := (adj_iff_joins _ _).2 ⟨parentCable v, he⟩
        exact reachable.trans adjacent.reachable
  exact h (rank u) u rfl

theorem exact_physical_dimensions :
    Fintype.card GeomVertex = 574 ∧ Fintype.card GeomCable = 777 ∧ Fintype.card GeomName = 42 := by
  simp [Fintype.card_fin, dimensions.1, dimensions.2.1, dimensions.2.2.1]

#print axioms no_parallel
#print axioms max_degree_eq_three
#print axioms leaf_iff_named_terminal
#print axioms all_terminal_roles_own_distinct_leaves
#print axioms graph_connected
#print axioms exact_physical_dimensions

end V2.Strict574
