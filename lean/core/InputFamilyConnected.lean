import InputFamilyProductFull

/-! Connectivity of the actual identified product, including all private paths. -/

namespace LiLi.InputFamily

private theorem reachable_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hadj : ∀ {u v}, G.Adj u v → H.Reachable (f u) (f v))
    {u v : V} (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (hadj h).trans ih

private theorem finite_chain_reachable {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (vertex : Fin (n + 1) → V)
    (edge : ∀ j : Fin n, G.Adj (vertex j.castSucc) (vertex j.succ))
    (i j : Fin (n + 1)) : G.Reachable (vertex i) (vertex j) := by
  have hroot : ∀ j, G.Reachable (vertex 0) (vertex j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ j ih => exact ih.trans (edge j).reachable
  exact (hroot i).symm.trans (hroot j)

theorem physicalProduct_connected {V E W E₂ : Type*}
    (outerGraph : EdgeGraph V E) (F : Set E) {d k : ℕ}
    (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F)
    (innerGraph : EdgeGraph ((Fin k × Bool) ⊕ W) E₂) (A : ℕ)
    (houter : (outerGraph.deleted ∅).Connected)
    (hinner : (innerGraph.deleted ∅).Connected)
    (hB : B.graph.Connected) :
    ((physicalProduct B (directedArc outerGraph F arcIndex)
      (directedArc_loopless outerGraph F arcIndex)
      (fun f : {e : E // e ∈ F} => outerGraph.endpoint f.val)
      (fun f => outerGraph.loopless f.val) innerGraph A).deleted ∅).Connected := by
  classical
  let arc := directedArc outerGraph F arcIndex
  let cutEndpoint : {e : E // e ∈ F} → Bool → V := fun f => outerGraph.endpoint f.val
  let H := (physicalProduct B arc (directedArc_loopless outerGraph F arcIndex)
    cutEndpoint (fun f => outerGraph.loopless f.val) innerGraph A).deleted ∅
  let o : Fin B.nLeft × V → PhysicalProductVertex B V W {e : E // e ∈ F} A := outerHost B A
  let im : Fin B.nRight → ((Fin k × Bool) ⊕ W) →
      PhysicalProductVertex B V W {e : E // e ∈ F} A :=
    fun r v => Sum.inl (innerEmbedding B arc r v)
  have innerReach (r : Fin B.nRight) (u v : (Fin k × Bool) ⊕ W) :
      H.Reachable (im r u) (im r v) := by
    apply reachable_image (im r) _ (hinner u v)
    rintro u v ⟨e, _, h | h⟩
    · exact SimpleGraph.Adj.reachable ⟨Sum.inr (r,e), Set.notMem_empty _,
        Or.inl ⟨congrArg (im r) h.1, congrArg (im r) h.2⟩⟩
    · exact SimpleGraph.Adj.reachable ⟨Sum.inr (r,e), Set.notMem_empty _,
        Or.inr ⟨congrArg (im r) h.1, congrArg (im r) h.2⟩⟩
  have cutReach (l : Fin B.nLeft) (f : {e : E // e ∈ F}) (i j : Fin (A + 2)) :
      H.Reachable (cutPathVertex B cutEndpoint A l f i)
        (cutPathVertex B cutEndpoint A l f j) := by
    apply finite_chain_reachable H (A + 1) (cutPathVertex B cutEndpoint A l f) _ i j
    intro e
    exact ⟨Sum.inl (l,f,e), Set.notMem_empty _, Or.inl ⟨rfl,rfl⟩⟩
  have incidence (l : Fin B.nLeft) (c : Fin d) (b : Bool) :
      im (B.edgeEquiv (l,c)).1 (Sum.inl ((B.edgeEquiv (l,c)).2,b)) = o (l,arc c b) := by
    simp [im,o,outerHost,innerEmbedding,B.first_color]
  have outerEdge (l : Fin B.nLeft) (e : E) :
      H.Reachable (o (l,outerGraph.endpoint e false)) (o (l,outerGraph.endpoint e true)) := by
    by_cases he : e ∈ F
    · have hc := cutReach l ⟨e,he⟩ (lineSource A false) (lineSource A true)
      simpa [cutPath_lineSource,cutEndpoint,o,outerHost] using hc
    · let c : Fin d := arcIndex.symm (⟨e,he⟩,false)
      have hi := innerReach (B.edgeEquiv (l,c)).1
        (Sum.inl ((B.edgeEquiv (l,c)).2,false))
        (Sum.inl ((B.edgeEquiv (l,c)).2,true))
      rw [incidence,incidence] at hi
      simpa [arc,directedArc,c] using hi
  have outerReach (l : Fin B.nLeft) (u v : V) : H.Reachable (o (l,u)) (o (l,v)) := by
    apply reachable_image (fun v => o (l,v)) _ (houter u v)
    rintro u v ⟨e, _, h | h⟩ <;> rcases h with ⟨rfl,rfl⟩
    · exact outerEdge l e
    · exact (outerEdge l e).symm
  obtain ⟨v₀,hv₀⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp houter
  obtain ⟨w₀,hw₀⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp hinner
  let rep : Fin B.nLeft ⊕ Fin B.nRight → PhysicalProductVertex B V W {e : E // e ∈ F} A :=
    Sum.elim (fun l => o (l,v₀)) (fun r => im r w₀)
  have incidenceReach (l : Fin B.nLeft) (r : Fin B.nRight)
      (hc : ∃ c, (B.edgeEquiv (l,c)).1 = r) : H.Reachable (rep (Sum.inl l)) (rep (Sum.inr r)) := by
    obtain ⟨c,hc⟩ := hc
    have hi := innerReach r (Sum.inl ((B.edgeEquiv (l,c)).2,false)) w₀
    have he : im r (Sum.inl ((B.edgeEquiv (l,c)).2,false)) = o (l,arc c false) := by
      simpa [hc] using incidence l c false
    rw [he] at hi
    exact (outerReach l v₀ (arc c false)).trans hi
  have repsReach (u v : Fin B.nLeft ⊕ Fin B.nRight) : H.Reachable (rep u) (rep v) := by
    apply reachable_image rep _ (hB u v)
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact incidenceReach l r' h
    · exact (incidenceReach l' r h).symm
    · exact h.elim
  have covered (v : PhysicalProductVertex B V W {e : E // e ∈ F} A) :
      ∃ u : Fin B.nLeft ⊕ Fin B.nRight, H.Reachable v (rep u) := by
    rcases v with (⟨l,v⟩ | ⟨r,w⟩) | ⟨l,f,j⟩
    · exact ⟨Sum.inl l, outerReach l v v₀⟩
    · exact ⟨Sum.inr r, innerReach r (Sum.inr w) w₀⟩
    · let p : Fin (A + 2) := ⟨j.val + 1, by have := j.isLt; omega⟩
      have hp : cutPathVertex (W := W) B cutEndpoint A l f p = Sum.inr (l,f,j) := by
        have hj := j.isLt
        simp [cutPathVertex,p,ne_of_lt hj]
      have hc := cutReach l f p (lineSource A false)
      rw [hp,cutPath_lineSource] at hc
      exact ⟨Sum.inl l, hc.trans (outerReach l (cutEndpoint f false) v₀)⟩
  letI : Nonempty (PhysicalProductVertex B V W {e : E // e ∈ F} A) :=
    ⟨o (⟨0,B.left_nonempty⟩,v₀)⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨a,ha⟩ := covered u
  obtain ⟨b,hb⟩ := covered v
  exact ha.trans ((repsReach a b).trans hb.symm)

#print axioms physicalProduct_connected

end LiLi.InputFamily
