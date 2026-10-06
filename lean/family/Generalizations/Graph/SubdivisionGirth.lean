import Generalizations.Graph.VariableSubdivisionTopology
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
Cycles in private edge subdivisions contain an entire old-edge path. Even
path lengths give an explicit two-coloring. These statements concern the
actual network graph, not an auxiliary incidence graph.
-/
namespace LiLi.Generalizations.Graph.VariableSubdivision
open LiLi.InputFamily
variable {V E : Type*} (G : EdgeGraph V E) (a : E → ℕ)

private theorem cycle_two_neighbors {X : Type*} {H : SimpleGraph X} {root v x y : X}
    (p : H.Walk root root) (hp : p.IsCycle) (hv : v ∈ p.support)
    (neighbors : ∀ w, H.Adj v w → w = x ∨ w = y) :
    x ∈ p.support ∧ y ∈ p.support := by
  obtain ⟨s,t,hst,he⟩ := Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_eq_two hv)
  have hs : s ∈ p.toSubgraph.neighborSet v := by rw [he]; simp
  have ht : t ∈ p.toSubgraph.neighborSet v := by rw [he]; simp
  have hsm : s ∈ p.support := p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts v hs)
  have htm : t ∈ p.support := p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts v ht)
  have hs' := neighbors s (p.toSubgraph.neighborSet_subset v hs)
  have ht' := neighbors t (p.toSubgraph.neighborSet_subset v ht)
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · exact (hst rfl).elim
  · exact ⟨hsm,htm⟩
  · exact ⟨htm,hsm⟩
  · exact (hst rfl).elim

theorem interior_neighbors (e : E) (j : Fin (a e+1)) (v : Vertex (V := V) a)
    (h : ((graph G a).deleted ∅).Adj (Sum.inr ⟨e,j⟩) v) :
    v = tail G a (before a e j) ∨ v = head G a (after a e j) := by
  obtain ⟨f,_,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ := h
  · have hf := (tail_eq_interior G a f e j).mp ht
    right
    exact hh.symm.trans (congrArg (head G a) hf)
  · have hf := (head_eq_interior G a f e j).mp ht
    left
    exact hh.symm.trans (congrArg (tail G a) hf)

theorem cycle_interior_neighbors {root : Vertex (V := V) a}
    (p : ((graph G a).deleted ∅).Walk root root) (hp : p.IsCycle)
    (e : E) (j : Fin (a e+1)) (hj : Sum.inr ⟨e,j⟩ ∈ p.support) :
    tail G a (before a e j) ∈ p.support ∧ head G a (after a e j) ∈ p.support :=
  cycle_two_neighbors p hp hj (interior_neighbors G a e j)

theorem cycle_all_interiors {root : Vertex (V := V) a}
    (p : ((graph G a).deleted ∅).Walk root root) (hp : p.IsCycle)
    (e : E) (j : Fin (a e+1)) (hj : Sum.inr ⟨e,j⟩ ∈ p.support) :
    ∀ k : Fin (a e+1), Sum.inr ⟨e,k⟩ ∈ p.support := by
  have down : ∀ n, ∀ hn : n < a e+1,
      Sum.inr (⟨e,⟨n,hn⟩⟩ : Interior a) ∈ p.support →
        Sum.inr (⟨e,0⟩ : Interior a) ∈ p.support := by
    intro n
    induction n with
    | zero => intro hn hm; exact hm
    | succ n ih =>
      intro hn hm
      have hh := (cycle_interior_neighbors G a p hp e ⟨n+1,hn⟩ hm).1
      apply ih (by omega)
      simpa [tail,before] using hh
  have hzero := down j.val j.isLt hj
  intro k
  obtain ⟨n,hn⟩ := k
  induction n with
  | zero => exact hzero
  | succ n ih =>
    have hn' : n < a e+1 := by omega
    have hh := (cycle_interior_neighbors G a p hp e ⟨n,hn'⟩ (ih hn')).2
    have heq := head_before G a e ⟨n+1,hn⟩
    change head G a (after a e ⟨n,hn'⟩) = _ at heq
    rw [heq] at hh
    exact hh

theorem cycle_edge_endpoints {root : Vertex (V := V) a}
    (p : ((graph G a).deleted ∅).Walk root root) (hp : p.IsCycle)
    (e : E) (j : Fin (a e+1)) (hj : Sum.inr ⟨e,j⟩ ∈ p.support) :
    Sum.inl (G.endpoint e false) ∈ p.support ∧ Sum.inl (G.endpoint e true) ∈ p.support := by
  have hall := cycle_all_interiors G a p hp e j hj
  constructor
  · have hh := (cycle_interior_neighbors G a p hp e 0 (hall 0)).1
    change tail G a (first a e) ∈ p.support at hh
    rwa [tail_first] at hh
  · have hh := (cycle_interior_neighbors G a p hp e (Fin.last (a e)) (hall _)).2
    change head G a (last a e) ∈ p.support at hh
    rwa [head_last] at hh

/-- Every cycle contains a private vertex of an actual physical edge path. -/
theorem cycle_has_interior {root : Vertex (V := V) a}
    (p : ((graph G a).deleted ∅).Walk root root) (hp : p.IsCycle) :
    ∃ e j, Sum.inr (⟨e,j⟩ : Interior a) ∈ p.support := by
  obtain ⟨f,_,h | h⟩ := p.adj_snd hp.not_nil
  obtain ⟨b,⟨e,j⟩,hb⟩ := private_endpoint G a f
  · refine ⟨e,j,?_⟩
    cases b
    · rw [← hb,h.1]
      exact p.start_mem_support
    · rw [← hb,h.2]
      exact p.getVert_mem_support 1
  · obtain ⟨b,⟨e,j⟩,hb⟩ := private_endpoint G a f
    refine ⟨e,j,?_⟩
    cases b
    · rw [← hb,h.2]
      exact p.getVert_mem_support 1
    · rw [← hb,h.1]
      exact p.start_mem_support

/-- Even the weaker lower bound by one complete path length suffices for
polynomial-girth amplification. The old graph need not be simple. -/
theorem cycle_length_lower {root : Vertex (V := V) a}
    (p : ((graph G a).deleted ∅).Walk root root) (hp : p.IsCycle) :
    ∃ e, a e+2 ≤ p.length := by
  classical
  obtain ⟨e,j,hj⟩ := cycle_has_interior G a p hp
  have hall := cycle_all_interiors G a p hp e j hj
  have hend := cycle_edge_endpoints G a p hp e j hj
  let vertices : Finset (Vertex (V := V) a) :=
    insert (Sum.inl (G.endpoint e false)) (insert (Sum.inl (G.endpoint e true))
      (Finset.univ.image (fun k : Fin (a e+1) => Sum.inr (⟨e,k⟩ : Interior a))))
  have hinj : Function.Injective (fun k : Fin (a e+1) =>
      (Sum.inr (⟨e,k⟩ : Interior a) : Vertex (V := V) a)) := by
    intro k l h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  have hcard : vertices.card = a e+3 := by
    simp [vertices, Finset.card_image_of_injective _ hinj, G.loopless e]
  have hsub : vertices ⊆ p.support.toFinset := by
    intro v hv
    simp only [vertices,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hv
    rcases hv with rfl | rfl | ⟨k,rfl⟩
    · exact List.mem_toFinset.mpr hend.1
    · exact List.mem_toFinset.mpr hend.2
    · exact List.mem_toFinset.mpr (hall k)
  have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le p.support)
  rw [hcard,p.length_support] at hc
  exact ⟨e,by omega⟩

theorem girth_lower (L : ℕ) (hL : ∀ e, L ≤ a e+2)
    {root : Vertex (V := V) a} (p : ((graph G a).deleted ∅).Walk root root)
    (hp : p.IsCycle) : L ≤ p.length := by
  obtain ⟨e,he⟩ := cycle_length_lower G a p hp
  exact (hL e).trans he

theorem egirth_lower (L : ℕ) (hL : ∀ e, L ≤ a e+2) :
    (L : ℕ∞) ≤ ((graph G a).deleted ∅).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro root p hp
  exact_mod_cast girth_lower G a L hL p hp

/-- Color is path-position parity; all original vertices have color zero. -/
def parityColor : Vertex (V := V) a → Fin 2
  | Sum.inl _ => 0
  | Sum.inr ⟨_,j⟩ => ⟨(j.val+1)%2, Nat.mod_lt _ (by decide)⟩

theorem parityColor_tail (f : Edge a) :
    (parityColor a (tail G a f)).val = f.2.val%2 := by
  unfold tail
  split_ifs with h
  · simp [parityColor,h]
  · simp only [parityColor]
    congr 1
    omega

theorem parityColor_head (heven : ∀ e, Even (a e+2)) (f : Edge a) :
    (parityColor a (head G a f)).val = (f.2.val+1)%2 := by
  unfold head
  split_ifs with h
  · obtain ⟨k,hk⟩ := heven f.1
    simp only [parityColor,Fin.val_zero]
    omega
  · rfl

theorem bipartite (heven : ∀ e, Even (a e+2)) : ((graph G a).deleted ∅).IsBipartite := by
  refine ⟨⟨parityColor a,?_⟩⟩
  intro u v h
  obtain ⟨f,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · intro he
    have hh := congrArg Fin.val he
    rw [endpoint_false,endpoint_true,parityColor_tail,parityColor_head G a heven] at hh
    omega
  · intro he
    have hh := congrArg Fin.val he
    rw [endpoint_false,endpoint_true,parityColor_tail,parityColor_head G a heven] at hh
    omega

#print axioms girth_lower
#print axioms egirth_lower
#print axioms bipartite
end LiLi.Generalizations.Graph.VariableSubdivision
