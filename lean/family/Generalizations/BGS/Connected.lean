import Generalizations.BGS.TensorGraph

/-! # Connectedness of the concrete one-way tensor

Each old outer adjacency is replaced by a reachable inner terminal pair.
Connectivity of the actual colored incidence graph then joins the copies.
This proof adapts the established physical-product argument without cut paths.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

private theorem reachable_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hadj : ∀ {u v}, G.Adj u v → H.Reachable (f u) (f v))
    {u v : V} (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (hadj h).trans ih

theorem tensor_connected {d k : ℕ} (B : ColoredCover d k) {V W E : Type*}
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (houter : (outer.deleted ∅).Connected)
    (hinner : (inner.deleted ∅).Connected)
    (hB : B.graph.Connected) :
    ((tensorGraph B outer inner).deleted ∅).Connected := by
  classical
  let H := (tensorGraph B outer inner).deleted ∅
  let o : Fin B.nLeft × V → TensorVertex B V W := Sum.inl
  let im : Fin B.nRight → ((Fin k × Bool) ⊕ W) → TensorVertex B V W :=
    innerEmbedding B outer.endpoint
  have innerReach (r : Fin B.nRight) (u v : (Fin k × Bool) ⊕ W) :
      H.Reachable (im r u) (im r v) := by
    apply reachable_image (im r) _ (hinner u v)
    rintro u v ⟨e,_,h | h⟩
    · exact SimpleGraph.Adj.reachable ⟨(r,e),Set.notMem_empty _,
        Or.inl ⟨congrArg (im r) h.1,congrArg (im r) h.2⟩⟩
    · exact SimpleGraph.Adj.reachable ⟨(r,e),Set.notMem_empty _,
        Or.inr ⟨congrArg (im r) h.1,congrArg (im r) h.2⟩⟩
  have incidence (l : Fin B.nLeft) (a : Fin d) (b : Bool) :
      im (B.edgeEquiv (l,a)).1 (Sum.inl ((B.edgeEquiv (l,a)).2,b)) =
        o (l,outer.endpoint a b) := by
    simp [im,o,innerEmbedding,B.first_color]
  have outerEdge (l : Fin B.nLeft) (e : Fin d) :
      H.Reachable (o (l,outer.endpoint e false)) (o (l,outer.endpoint e true)) := by
    have hi := innerReach (B.edgeEquiv (l,e)).1
      (Sum.inl ((B.edgeEquiv (l,e)).2,false))
      (Sum.inl ((B.edgeEquiv (l,e)).2,true))
    rw [incidence,incidence] at hi
    exact hi
  have outerReach (l : Fin B.nLeft) (u v : V) :
      H.Reachable (o (l,u)) (o (l,v)) := by
    apply reachable_image (fun v => o (l,v)) _ (houter u v)
    rintro u v ⟨e,_,h | h⟩ <;> rcases h with ⟨rfl,rfl⟩
    · exact outerEdge l e
    · exact (outerEdge l e).symm
  obtain ⟨v₀,hv₀⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp houter
  obtain ⟨w₀,hw₀⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp hinner
  let rep : Fin B.nLeft ⊕ Fin B.nRight → TensorVertex B V W :=
    Sum.elim (fun l => o (l,v₀)) (fun r => im r w₀)
  have incidenceReach (l : Fin B.nLeft) (r : Fin B.nRight)
      (hc : ∃ a, (B.edgeEquiv (l,a)).1 = r) :
      H.Reachable (rep (Sum.inl l)) (rep (Sum.inr r)) := by
    obtain ⟨a,ha⟩ := hc
    have hi := innerReach r (Sum.inl ((B.edgeEquiv (l,a)).2,false)) w₀
    have he : im r (Sum.inl ((B.edgeEquiv (l,a)).2,false)) =
        o (l,outer.endpoint a false) := by
      simpa [ha] using incidence l a false
    rw [he] at hi
    exact (outerReach l v₀ (outer.endpoint a false)).trans hi
  have repsReach (u v : Fin B.nLeft ⊕ Fin B.nRight) : H.Reachable (rep u) (rep v) := by
    apply reachable_image rep _ (hB u v)
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact incidenceReach l r' h
    · exact (incidenceReach l' r h).symm
    · exact h.elim
  have covered (v : TensorVertex B V W) :
      ∃ u : Fin B.nLeft ⊕ Fin B.nRight, H.Reachable v (rep u) := by
    rcases v with ⟨l,v⟩ | ⟨r,w⟩
    · exact ⟨Sum.inl l,outerReach l v v₀⟩
    · exact ⟨Sum.inr r,innerReach r (Sum.inr w) w₀⟩
  letI : Nonempty (TensorVertex B V W) := ⟨o (⟨0,B.left_nonempty⟩,v₀)⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨a,ha⟩ := covered u
  obtain ⟨b,hb⟩ := covered v
  exact ha.trans ((repsReach a b).trans hb.symm)

#print axioms tensor_connected

end LiLi.Generalizations.BGS
