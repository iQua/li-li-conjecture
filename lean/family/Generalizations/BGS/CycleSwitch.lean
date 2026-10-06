import Generalizations.BGS.NeighborhoodBound
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Walk-level helpers for the quantitative color switch

These lemmas extract the path remaining after deleting a chosen edge of an
actual simple cycle. They are preparatory facts; the full two-edge cycle
elimination theorem is still a separate obligation.
-/

namespace LiLi.Generalizations.BGS

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem cycle_append_comm {u v : V} (p : G.Walk u v) (q : G.Walk v u)
    (h : (p.append q).IsCycle) : (q.append p).IsCycle := by
  refine ⟨⟨⟨?_⟩,?_⟩,?_⟩
  · have hh := h.isTrail.edges_nodup
    rw [Walk.edges_append] at hh ⊢
    exact List.nodup_append_comm.mp hh
  · intro hn
    have hz := congrArg Walk.length hn
    have hp := h.three_le_length
    simp only [Walk.length_append,Walk.length_nil] at hz hp
    omega
  · have hh := h.support_nodup
    rw [Walk.tail_support_append] at hh ⊢
    exact List.nodup_append_comm.mp hh

private theorem cycle_edge_tail_of_subwalk {w u v : V} (p : G.Walk w w)
    (hp : p.IsCycle) (h : G.Adj u v) (hs : h.toWalk.IsSubwalk p) :
    ∃ q : G.Walk v u, q.IsPath ∧ s(u,v) ∉ q.edges ∧ q.length+1 = p.length := by
  obtain ⟨a,b,rfl⟩ := hs
  have hc : (a.append (h.toWalk.append b)).IsCycle := by
    simpa only [Walk.append_assoc] using hp
  have hr := cycle_append_comm a (h.toWalk.append b) hc
  have hc' : (Walk.cons h (b.append a)).IsCycle := by
    simpa only [Walk.append_assoc,Adj.toWalk,Walk.cons_append,Walk.nil_append] using hr
  obtain ⟨hq,he⟩ := (Walk.cons_isCycle_iff _ _).mp hc'
  refine ⟨b.append a,hq,he,?_⟩
  simp only [Walk.length_append,Adj.toWalk,Walk.length_cons,Walk.length_nil]
  omega

/-- Removing a specified undirected edge from a simple cycle leaves an
actual path, avoids that edge, and subtracts exactly one hop. -/
theorem cycle_edge_tail {w u v : V} (p : G.Walk w w) (hp : p.IsCycle)
    (h : G.Adj u v) (he : s(u,v) ∈ p.edges) :
    ∃ q : G.Walk v u, q.IsPath ∧ s(u,v) ∉ q.edges ∧ q.length+1 = p.length := by
  rcases (Walk.isSubwalk_toWalk_iff_mem_edges h).mpr he with hs | hs
  · exact cycle_edge_tail_of_subwalk p hp h hs
  · obtain ⟨q,hq,hqe,hlen⟩ := cycle_edge_tail_of_subwalk p hp h.symm hs
    refine ⟨q.reverse,hq.reverse,?_,?_⟩
    · simpa only [Walk.edges_reverse,List.mem_reverse,Sym2.eq_swap] using hqe
    · simpa only [Walk.length_reverse] using hlen

/-- An alternate simple path around an old edge cannot be shorter than the
old girth minus one. This is the bound used for cycles containing both new edges. -/
theorem alternate_path_girth_bound {r : ℕ}
    (hg : ∀ w (c : G.Walk w w), c.IsCycle → r ≤ c.length)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.IsPath)
    (he : s(u,v) ∉ p.edges) : r ≤ p.length + 1 := by
  have hc := (Walk.cons_isCycle_iff p h).mpr ⟨hp,he⟩
  simpa using hg u (Walk.cons h p) hc

private theorem path_split_edge_avoids {H : SimpleGraph V} {a b c d : V}
    (p : H.Walk a b) (h : H.Adj b c) (q : H.Walk c d)
    (hp : ((p.append h.toWalk).append q).IsPath) :
    s(b,c) ∉ p.edges ∧ s(b,c) ∉ q.edges := by
  have hh := hp.isTrail.edges_nodup
  simp only [Walk.edges_append,Adj.toWalk,Walk.edges_cons,Walk.edges_nil,
    List.append_assoc,List.singleton_append,List.nodup_append,List.nodup_cons] at hh
  exact ⟨fun he => hh.2.2 _ he _ (by simp) rfl,hh.2.1.1⟩

/-- The local two-switch obstruction. A short new cycle cannot use the first
fresh edge: it would yield either a forbidden cross-path, or two alternate
old-edge paths whose combined length is at least twice the old girth. -/
theorem short_cycle_avoids_first_switch_edge {H : SimpleGraph V}
    {u v x y : V} {r g : ℕ} (hr : 0 < r) (hrg : r ≤ g)
    (old₁ : G.Adj u v) (old₂ : G.Adj x y)
    (new₁ : H.Adj u y) (new₂ : H.Adj x v)
    (hg : ∀ w (c : G.Walk w w), c.IsCycle → r ≤ c.length)
    (retain : ∀ e, e ∈ H.edgeSet → e ≠ s(u,y) → e ≠ s(x,v) →
      e ∈ G.edgeSet ∧ e ≠ s(u,v) ∧ e ≠ s(x,y))
    (far₁ : ∀ p : G.Walk u y, g < p.length)
    (far₂ : ∀ p : G.Walk v y, g < p.length)
    {w : V} (c : H.Walk w w) (hc : c.IsCycle) (hlen : c.length ≤ r) :
    s(u,y) ∉ c.edges := by
  intro he
  obtain ⟨p,hp,hpn,hlp⟩ := cycle_edge_tail c hc new₁ he
  have oldOnly {a b : V} (q : H.Walk a b)
      (hn₁ : s(u,y) ∉ q.edges) (hn₂ : s(x,v) ∉ q.edges) :
      ∀ e, e ∈ q.edges → e ∈ G.edgeSet := by
    intro e he
    exact (retain e (q.edges_subset_edgeSet he)
      (by rintro rfl; exact hn₁ he) (by rintro rfl; exact hn₂ he)).1
  have avoidsOld {a b : V} (q : H.Walk a b)
      (hn₁ : s(u,y) ∉ q.edges) (hn₂ : s(x,v) ∉ q.edges) :
      s(u,v) ∉ q.edges ∧ s(x,y) ∉ q.edges := by
    constructor
    · intro he
      exact (retain _ (q.edges_subset_edgeSet he)
        (by intro h; exact hn₁ (h ▸ he)) (by intro h; exact hn₂ (h ▸ he))).2.1 rfl
    · intro he
      exact (retain _ (q.edges_subset_edgeSet he)
        (by intro h; exact hn₁ (h ▸ he)) (by intro h; exact hn₂ (h ▸ he))).2.2 rfl
  by_cases hn₂ : s(x,v) ∈ p.edges
  · rcases (Walk.isSubwalk_toWalk_iff_mem_edges new₂).mpr hn₂ with hs | hs
    · obtain ⟨a,b,hpab⟩ := hs
      have hab : ((a.append new₂.toWalk).append b).IsPath := hpab ▸ hp
      obtain ⟨ha₂,hb₂⟩ := path_split_edge_avoids a new₂ b hab
      have ha₁ : s(u,y) ∉ a.edges := by
        intro he
        apply hpn
        rw [hpab,Walk.edges_append,Walk.edges_append]
        simp only [List.mem_append]
        exact Or.inl (Or.inl he)
      have hb₁ : s(u,y) ∉ b.edges := by
        intro he
        apply hpn
        rw [hpab,Walk.edges_append]
        exact List.mem_append_right _ he
      let a' := a.transfer G (oldOnly a ha₁ ha₂)
      let b' := b.transfer G (oldOnly b hb₁ hb₂)
      have haPath : a'.IsPath := hab.of_append_left.of_append_left.transfer _
      have hbPath : b'.IsPath := hab.of_append_right.transfer _
      have haOld : s(x,y) ∉ a'.edges := by
        simpa only [a',Walk.edges_transfer] using (avoidsOld a ha₁ ha₂).2
      have hbOld : s(u,v) ∉ b'.edges := by
        simpa only [b',Walk.edges_transfer] using (avoidsOld b hb₁ hb₂).1
      have hga := alternate_path_girth_bound hg old₂ a' haPath haOld
      have hgb := alternate_path_girth_bound hg old₁ b' hbPath hbOld
      simp only [a',b',Walk.length_transfer] at hga hgb
      rw [hpab] at hlp
      simp only [Walk.length_append,Adj.toWalk,Walk.length_cons,Walk.length_nil] at hlp
      omega
    · obtain ⟨a,b,hpab⟩ := hs
      have hab : ((a.append new₂.symm.toWalk).append b).IsPath := hpab ▸ hp
      obtain ⟨ha₂,_⟩ := path_split_edge_avoids a new₂.symm b hab
      have ha₂' : s(x,v) ∉ a.edges := by simpa only [Sym2.eq_swap] using ha₂
      have ha₁ : s(u,y) ∉ a.edges := by
        intro he
        apply hpn
        rw [hpab,Walk.edges_append,Walk.edges_append]
        simp only [List.mem_append]
        exact Or.inl (Or.inl he)
      let a' := a.transfer G (oldOnly a ha₁ ha₂')
      have hfar := far₂ a'.reverse
      simp only [Walk.length_reverse,a',Walk.length_transfer] at hfar
      rw [hpab] at hlp
      simp only [Walk.length_append,Adj.toWalk,Walk.length_cons,Walk.length_nil] at hlp
      omega
  · let p' := p.transfer G (oldOnly p hpn hn₂)
    have hfar := far₁ p'.reverse
    simp only [Walk.length_reverse,p',Walk.length_transfer] at hfar
    omega

/-- Every cycle no longer than the old girth uses only retained old edges. -/
theorem short_switch_cycle_uses_old_edges {H : SimpleGraph V}
    {u v x y : V} {r g : ℕ} (hr : 0 < r) (hrg : r ≤ g)
    (old₁ : G.Adj u v) (old₂ : G.Adj x y)
    (new₁ : H.Adj u y) (new₂ : H.Adj x v)
    (hg : ∀ w (c : G.Walk w w), c.IsCycle → r ≤ c.length)
    (retain : ∀ e, e ∈ H.edgeSet → e ≠ s(u,y) → e ≠ s(x,v) →
      e ∈ G.edgeSet ∧ e ≠ s(u,v) ∧ e ≠ s(x,y))
    (farUY : ∀ p : G.Walk u y, g < p.length)
    (farVY : ∀ p : G.Walk v y, g < p.length)
    (farVX : ∀ p : G.Walk v x, g < p.length)
    {w : V} (c : H.Walk w w) (hc : c.IsCycle) (hlen : c.length ≤ r) :
    ∀ e, e ∈ c.edges → e ∈ G.edgeSet := by
  have h₁ := short_cycle_avoids_first_switch_edge hr hrg old₁ old₂ new₁ new₂
    hg retain farUY farVY c hc hlen
  have h₂ := short_cycle_avoids_first_switch_edge hr hrg old₂ old₁ new₂ new₁ hg
    (fun e he hn₂ hn₁ => by
      obtain ⟨he',ho₁,ho₂⟩ := retain e he hn₁ hn₂
      exact ⟨he',ho₂,ho₁⟩)
    (fun p => by simpa only [Walk.length_reverse] using farVX p.reverse)
    (fun p => by simpa only [Walk.length_reverse] using farVY p.reverse) c hc hlen
  intro e he
  exact (retain e (c.edges_subset_edgeSet he)
    (by rintro rfl; exact h₁ he) (by rintro rfl; exact h₂ he)).1

#print axioms cycle_edge_tail
#print axioms alternate_path_girth_bound
#print axioms short_cycle_avoids_first_switch_edge
#print axioms short_switch_cycle_uses_old_edges

end LiLi.Generalizations.BGS
