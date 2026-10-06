import Generalizations.Graph.VariableSubdivision
import Generalizations.BGS.Degree

/-! Actual topology and physical incidence counts of variable private edge paths. -/
namespace LiLi.Generalizations.Graph.VariableSubdivision
open LiLi.InputFamily LiLi.Generalizations.BGS
variable {V E : Type*} (G : EdgeGraph V E) (a : E → ℕ)


/-- The two neighbors of a private point are distinct, including paths of length two. -/
theorem private_neighbors_distinct (e : E) (j : Fin (a e+1)) :
    head G a (after a e j) ≠ tail G a (before a e j) := by
  intro h
  unfold head tail after before at h
  split_ifs at h <;> try contradiction
  all_goals first
    | exact G.loopless e (Sum.inl.inj h).symm
    | have hh := congrArg (fun z : Interior a => z.2.val) (Sum.inr.inj h)
      dsimp at hh
      omega

/-- Private paths of length at least two remove old parallel incidences. -/
theorem simple : NoParallelEdges (graph G a) := by
  intro e f h
  obtain ⟨b,⟨g,j⟩,hb⟩ := private_endpoint G a e
  rcases h with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · cases b
    · have he := (tail_eq_interior G a e g j).mp hb
      have hf := (tail_eq_interior G a f g j).mp (ht.symm.trans hb)
      exact he.trans hf.symm
    · have he := (head_eq_interior G a e g j).mp hb
      have hf := (head_eq_interior G a f g j).mp (hh.symm.trans hb)
      exact he.trans hf.symm
  · exfalso
    cases b
    · have he := (tail_eq_interior G a e g j).mp hb
      have hf := (head_eq_interior G a f g j).mp (ht.symm.trans hb)
      subst e
      subst f
      exact private_neighbors_distinct G a g j hh
    · have he := (head_eq_interior G a e g j).mp hb
      have hf := (tail_eq_interior G a f g j).mp (hh.symm.trans hb)
      subst e
      subst f
      exact private_neighbors_distinct G a g j ht.symm

noncomputable def originalPortEquiv (v : V) :
    IncidentPort (graph G a) (Sum.inl v) ≃ IncidentPort G v where
  toFun p := ⟨(p.val.1.1,p.val.2),by
    rcases p with ⟨⟨⟨e,j⟩,b⟩,hp⟩
    cases b
    · exact ((tail_eq_original G a ⟨e,j⟩ v).mp hp).2
    · exact ((head_eq_original G a ⟨e,j⟩ v).mp hp).2⟩
  invFun p := ⟨((if p.val.2 then last a p.val.1 else first a p.val.1),p.val.2),by
    rcases p with ⟨⟨e,b⟩,hp⟩
    cases b <;> simpa using congrArg (Sum.inl : V → Vertex (V := V) a) hp⟩
  left_inv p := by
    rcases p with ⟨⟨⟨e,j⟩,b⟩,hp⟩
    apply Subtype.ext
    cases b
    · have hj := ((tail_eq_original G a ⟨e,j⟩ v).mp hp).1
      change (first a e,false) = (⟨e,j⟩,false)
      have he : first a e = ⟨e,j⟩ := by
        exact congrArg (fun q : Fin (a e+2) => (⟨e,q⟩ : Edge a)) (Fin.ext hj.symm)
      rw [he]
    · have hj := ((head_eq_original G a ⟨e,j⟩ v).mp hp).1
      change (last a e,true) = (⟨e,j⟩,true)
      have he : last a e = ⟨e,j⟩ := by
        exact congrArg (fun q : Fin (a e+2) => (⟨e,q⟩ : Edge a)) (Fin.ext hj.symm)
      rw [he]
  right_inv p := by
    rcases p with ⟨⟨e,b⟩,hp⟩
    cases b <;> rfl

noncomputable def interiorPortEquiv (e : E) (j : Fin (a e+1)) :
    IncidentPort (graph G a) (Sum.inr ⟨e,j⟩) ≃ Bool where
  toFun p := p.val.2
  invFun b := ⟨((if b then before a e j else after a e j),b),by cases b <;> simp⟩
  left_inv p := by
    rcases p with ⟨⟨f,b⟩,hp⟩
    apply Subtype.ext
    cases b
    · have he := (tail_eq_interior G a f e j).mp hp
      simp [he]
    · have he := (head_eq_interior G a f e j).mp hp
      simp [he]
  right_inv b := rfl

theorem original_degree [Fintype E] (v : V) :
    incidenceDegree (graph G a) (Sum.inl v) = incidenceDegree G v :=
  Nat.card_congr (originalPortEquiv G a v)

theorem interior_degree [Fintype E] (e : E) (j : Fin (a e+1)) :
    incidenceDegree (graph G a) (Sum.inr ⟨e,j⟩) = 2 := by
  rw [incidenceDegree, Nat.card_congr (interiorPortEquiv G a e j)]
  simp

theorem degree_le_three [Fintype E] (h : ∀ v, incidenceDegree G v ≤ 3) :
    ∀ v, incidenceDegree (graph G a) v ≤ 3 := by
  rintro (v | ⟨e,j⟩)
  · rw [original_degree]; exact h v
  · rw [interior_degree]; omega

/-- Every newly inserted private point is connected along its actual edge path. -/
theorem original_to_interior (e : E) (j : Fin (a e+1)) :
    ((graph G a).deleted ∅).Reachable (Sum.inl (G.endpoint e false)) (Sum.inr ⟨e,j⟩) := by
  obtain ⟨n,hn⟩ := j
  induction n with
  | zero =>
    apply SimpleGraph.Adj.reachable
    refine ⟨first a e,by simp,Or.inl ⟨?_,?_⟩⟩
    · exact tail_first G a e
    · simpa [first,before] using head_before G a e ⟨0,hn⟩
  | succ n ih =>
    have hn' : n < a e+1 := by omega
    apply (ih hn').trans
    apply SimpleGraph.Adj.reachable
    refine ⟨before a e ⟨n+1,hn⟩,by simp,Or.inl ⟨?_,?_⟩⟩
    · change tail G a (before a e ⟨n+1,hn⟩) = _
      simp [tail,before]
    · exact head_before G a e ⟨n+1,hn⟩

theorem original_endpoints_reachable (e : E) :
    ((graph G a).deleted ∅).Reachable (Sum.inl (G.endpoint e false))
      (Sum.inl (G.endpoint e true)) := by
  apply (original_to_interior G a e (Fin.last (a e))).trans
  apply SimpleGraph.Adj.reachable
  refine ⟨last a e,by simp,Or.inl ⟨?_,head_last G a e⟩⟩
  change tail G a (last a e) = _
  simp [tail,last,Fin.ext_iff]

/-- Connectivity is transported by paths, without needing a walk-projection surrogate. -/
theorem original_reachable {u v : V} (h : (G.deleted ∅).Reachable u v) :
    ((graph G a).deleted ∅).Reachable (Sum.inl u) (Sum.inl v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u w v hw p ih =>
    apply SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨e,_,he | he⟩ := hw
    · rcases he with ⟨rfl,rfl⟩
      exact original_endpoints_reachable G a e
    · rcases he with ⟨rfl,rfl⟩
      exact (original_endpoints_reachable G a e).symm

theorem connected (h : (G.deleted ∅).Connected) : ((graph G a).deleted ∅).Connected := by
  obtain ⟨root,hr⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp h
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl root,?_⟩
  rintro (v | ⟨e,j⟩)
  · exact original_reachable G a (hr v)
  · exact (original_reachable G a (hr (G.endpoint e false))).trans
      (original_to_interior G a e j)

#print axioms simple
#print axioms original_degree
#print axioms interior_degree
#print axioms connected
end LiLi.Generalizations.Graph.VariableSubdivision
