import Generalizations.BGS.CycleSwitch
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

/-! Finite, graph-independent cycle traces and exact extremal choices. -/

namespace LiLi.Generalizations.BGS

open SimpleGraph

variable {V : Type*}

/-- Vertex traces permit literal comparison across different edge relations. -/
def CycleTrace (G : SimpleGraph V) (r : ℕ) (f : Fin (r+1) → V) : Prop :=
  ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.support = List.ofFn f

noncomputable def cycleTraces [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    Finset (Fin (r+1) → V) := by
  classical
  exact Finset.univ.filter (CycleTrace G r)

@[simp] theorem mem_cycleTraces [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (f : Fin (r+1) → V) : f ∈ cycleTraces G r ↔ CycleTrace G r f := by
  classical
  simp [cycleTraces]

theorem cycleTrace_length {G : SimpleGraph V} {r : ℕ} {f : Fin (r+1) → V}
    {w : V} {p : G.Walk w w} (h : p.support = List.ofFn f) : p.length = r := by
  have hh := congrArg List.length h
  simpa only [Walk.length_support,List.length_ofFn,Nat.add_left_inj] using hh

theorem walk_has_support_function {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {r : ℕ} (hlen : p.length = r) :
    ∃ f : Fin (r+1) → V, p.support = List.ofFn f := by
  have hs : p.support.length = r+1 := p.length_support.trans (by rw [hlen])
  let f : Fin (r+1) → V := fun i => p.support.get (Fin.cast hs.symm i)
  refine ⟨f,?_⟩
  have he : List.ofFn f = p.support := by
    apply List.ext_getElem
    · simp [hs]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  exact he.symm

theorem cycle_has_trace {G : SimpleGraph V} {w : V} (p : G.Walk w w)
    (hp : p.IsCycle) : ∃ f : Fin (p.length+1) → V, CycleTrace G p.length f := by
  obtain ⟨f,hf⟩ := walk_has_support_function p rfl
  exact ⟨f,w,p,hp,hf⟩

theorem cycleTraces_subset_of_transfer [Fintype V] {G H : SimpleGraph V} {r : ℕ}
    (ht : ∀ w (p : H.Walk w w), p.IsCycle → p.length = r →
      ∀ e, e ∈ p.edges → e ∈ G.edgeSet) : cycleTraces H r ⊆ cycleTraces G r := by
  intro f hf
  obtain ⟨w,p,hp,hs⟩ := (mem_cycleTraces H r f).mp hf
  have he := ht w p hp (cycleTrace_length hs)
  apply (mem_cycleTraces G r f).mpr
  exact ⟨w,p.transfer G he,hp.transfer he,by simpa using hs⟩

theorem cycle_trace_absent_of_deleted_edge {G H : SimpleGraph V} {r : ℕ}
    {f : Fin (r+1) → V} {w u v : V} (p : G.Walk w w)
    (hs : p.support = List.ofFn f) (he : s(u,v) ∈ p.edges) (hdel : ¬ H.Adj u v) :
    ¬ CycleTrace H r f := by
  rintro ⟨z,q,_hq,hqs⟩
  have hh : p.support = q.support := hs.trans hqs.symm
  rcases Walk.infix_support_iff_mem_edges.mpr he with h | h
  · rw [hh] at h
    exact hdel (q.adj_of_infix_support h)
  · rw [hh] at h
    exact hdel (q.adj_of_infix_support h).symm

/-- Exact finite lexicographic optimization, with no existence oracle. -/
theorem exists_max_rank_min_cost {A : Type*} [Fintype A] [Nonempty A]
    (rank cost : A → ℕ) :
    ∃ a, (∀ b, rank b ≤ rank a) ∧ (∀ b, rank b = rank a → cost a ≤ cost b) := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ rank Finset.univ_nonempty
  let S := Finset.univ.filter (fun b => rank b = rank a)
  have hs : S.Nonempty := ⟨a,by simp [S]⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S cost hs
  have hb' : rank b = rank a := (Finset.mem_filter.mp hb).2
  refine ⟨b,?_,?_⟩
  · intro c
    rw [hb']
    exact ha c (Finset.mem_univ c)
  · intro c hc
    exact hmin c (by simp [S,hc,hb'])

noncomputable def truncatedGirth (G : SimpleGraph V) (g : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, n = g+1 ∨ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = n from
    ⟨g+1,Or.inl rfl⟩)

theorem truncatedGirth_le (G : SimpleGraph V) (g : ℕ) : truncatedGirth G g ≤ g+1 := by
  classical
  unfold truncatedGirth
  exact Nat.find_min' _ (Or.inl rfl)

theorem truncatedGirth_le_cycle {G : SimpleGraph V} (g : ℕ) {w : V}
    (p : G.Walk w w) (hp : p.IsCycle) : truncatedGirth G g ≤ p.length := by
  classical
  unfold truncatedGirth
  exact Nat.find_min' _ (Or.inr ⟨w,p,hp,rfl⟩)

theorem truncatedGirth_spec (G : SimpleGraph V) (g : ℕ) :
    truncatedGirth G g = g+1 ∨
      ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = truncatedGirth G g := by
  classical
  unfold truncatedGirth
  exact Nat.find_spec (show ∃ n, n = g+1 ∨
    ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = n from ⟨g+1,Or.inl rfl⟩)

theorem truncatedGirth_lower_of_no_short_cycles (G : SimpleGraph V) {g r : ℕ}
    (hr : r ≤ g+1) (h : ∀ w (p : G.Walk w w), p.IsCycle → r ≤ p.length) :
    r ≤ truncatedGirth G g := by
  rcases truncatedGirth_spec G g with he | ⟨w,p,hp,he⟩
  · simpa [he] using hr
  · simpa [he] using h w p hp

#print axioms cycle_has_trace
#print axioms cycleTraces_subset_of_transfer
#print axioms exists_max_rank_min_cost
#print axioms truncatedGirth_spec

end LiLi.Generalizations.BGS
