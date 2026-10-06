import Generalizations.BGS.InstanceAdapter
import Generalizations.Code.VariableSubdivisionCode
import Generalizations.Graph.VariableSubdivisionMetric
import Generalizations.Graph.VariableSubdivisionTopology
import Generalizations.Graph.SubdivisionGirth

/-! Actual uniform subdivision of each scalar instance, retaining its routing ceiling. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

open LiLi.InputFamily LiLi.RoutingMetric LiLi.Generalizations.Code LiLi.Generalizations.Graph
open scoped BigOperators

abbrev uniformExtra (S : ScalarInstance) (L : ℕ) : Fin S.m → ℕ := fun _ => L-2
abbrev UniformVertex (S : ScalarInstance) (L : ℕ) := VariableSubdivision.Vertex (V := S.Vertex) (S.uniformExtra L)
abbrev UniformEdge (S : ScalarInstance) (L : ℕ) := VariableSubdivision.Edge (S.uniformExtra L)
def uniformRawGraph (S : ScalarInstance) (L : ℕ) := VariableSubdivision.graph S.graph (S.uniformExtra L)
def uniformSource (S : ScalarInstance) (L : ℕ) (i : Fin S.k) : S.UniformVertex L := Sum.inl (Sum.inl (i,false))
def uniformSink (S : ScalarInstance) (L : ℕ) (i : Fin S.k) : S.UniformVertex L := Sum.inl (Sum.inl (i,true))

@[simp] theorem uniform_length (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) (e : Fin S.m) :
    S.uniformExtra L e+2 = L := Nat.sub_add_cancel hL

theorem constant_walk_length {V E : Type*} (tail head : E → V) (c : ℤ)
    {u v : V} (p : UWalk tail head u v) : p.length (fun _ => c) = c*(p.hops:ℤ) := by
  induction p with
  | nil => simp [UWalk.length,UWalk.hops]
  | forward e p ih => simp [UWalk.length,UWalk.hops,ih]; ring
  | backward e p ih => simp [UWalk.length,UWalk.hops,ih]; ring

theorem uniform_distance (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    (S.uniformRawGraph L).OwnPairDistanceAtLeast ∅ (S.uniformSource L) (S.uniformSink L) (L*S.b) := by
  intro i p
  have reach : ∀ v, Nonempty (UWalk (fun e => S.graph.endpoint e false)
      (fun e => S.graph.endpoint e true) (Sum.inl (i,false)) v) := by
    intro v
    obtain ⟨w⟩ := S.connected (Sum.inl (i,false)) v
    exact ⟨WeightedWalkPotential.ofSimpleWalk S.graph w⟩
  have hd : ∀ w : UWalk (fun e => S.graph.endpoint e false) (fun e => S.graph.endpoint e true)
      (Sum.inl (i,false)) (Sum.inl (i,true)), ((L*S.b:ℕ):ℤ) ≤
        w.length (fun e => ((S.uniformExtra L e+2:ℕ):ℤ)) := by
    intro w
    have hw := deleted_distance_from_simpleGraph (S.graph.deleted ∅) (fun _ : Fin S.m => 0)
      (fun e _ => ⟨e,Set.notMem_empty _,Or.inl ⟨rfl,rfl⟩⟩) S.b (S.distance i) w (uwalk_marks_zero w)
    simp only [uniform_length S L hL,constant_walk_length]
    exact_mod_cast Nat.mul_le_mul_left L hw
  have hp := VariableSubdivision.walk_lower S.graph (S.uniformExtra L) (Sum.inl (i,false)) (Sum.inl (i,true))
    ((L*S.b:ℕ):ℤ) reach hd (WeightedWalkPotential.ofSimpleWalk (S.uniformRawGraph L) p)
  have hn : L*S.b ≤ (WeightedWalkPotential.ofSimpleWalk (S.uniformRawGraph L) p).hops := by exact_mod_cast hp
  exact hn.trans_eq (WeightedWalkPotential.ofSimpleWalk_hops (S.uniformRawGraph L) p)

noncomputable def uniformSubdivision (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) : ScalarInstance := by
  classical
  let a := S.uniformExtra L
  let G := S.uniformRawGraph L
  have ht : Function.Injective (fun p : Fin S.k × Bool =>
      if p.2 then S.uniformSink L p.1 else S.uniformSource L p.1) := by
    have hf : (fun p : Fin S.k × Bool => if p.2 then S.uniformSink L p.1 else S.uniformSource L p.1) =
        (fun p => (Sum.inl (Sum.inl p) : S.UniformVertex L)) := by
      funext p
      rcases p with ⟨i,b⟩
      cases b <;> rfl
    rw [hf]
    exact Sum.inl_injective.comp Sum.inl_injective
  have hleaf : ∀ p : Fin S.k × Bool,
      incidenceDegree G (if p.2 then S.uniformSink L p.1 else S.uniformSource L p.1) = 1 := by
    rintro ⟨i,b⟩
    cases b <;> exact (VariableSubdivision.original_degree S.graph a _).trans (S.leaf _)
  have hprivate : ∀ e, ∃ b, G.endpoint e b ∉ Set.range
      (fun p : Fin S.k × Bool => if p.2 then S.uniformSink L p.1 else S.uniformSource L p.1) := by
    intro e
    obtain ⟨b,w,hb⟩ := VariableSubdivision.private_endpoint S.graph a e
    refine ⟨b,?_⟩
    rintro ⟨⟨i,c⟩,hc⟩
    have hbe : G.endpoint e b = Sum.inr w := hb
    cases c
    · change Sum.inl (Sum.inl (i,false)) = G.endpoint e b at hc
      rw [hbe] at hc
      contradiction
    · change Sum.inl (Sum.inl (i,true)) = G.endpoint e b at hc
      rw [hbe] at hc
      contradiction
  let code := VariableSubdivisionCode.code S.code S.edge_bijective S.direction_false a
  exact ofGraph G (S.uniformSource L) (S.uniformSink L) ht (by simpa using S.k_pos)
    (L*S.b) (S.T*VariableSubdivisionCode.scale a) (Nat.mul_pos (by omega) S.b_pos)
    (Nat.mul_pos S.T_pos (by dsimp [VariableSubdivisionCode.scale]; omega))
    (VariableSubdivision.connected S.graph a S.connected) (VariableSubdivision.simple S.graph a)
    (VariableSubdivision.degree_le_three S.graph a S.degree) hleaf hprivate (S.uniform_distance L hL)
    code (VariableSubdivisionCode.code_edge_bijective S.code S.edge_bijective S.direction_false a)
    (VariableSubdivisionCode.code_direction S.code S.edge_bijective S.direction_false a)

@[simp] theorem uniformSubdivision_k (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    (S.uniformSubdivision L hL).k = S.k := by
  change Fintype.card (Fin S.k) = _
  simp

@[simp] theorem uniformSubdivision_b (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    (S.uniformSubdivision L hL).b = L*S.b := rfl

@[simp] theorem uniformSubdivision_m (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    (S.uniformSubdivision L hL).m = L*S.m := by
  change Fintype.card (VariableSubdivision.Edge (S.uniformExtra L)) = _
  rw [VariableSubdivision.edge_card]
  simp [uniform_length S L hL,Nat.mul_comm]

noncomputable def uniformSubdivisionIso (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    ((S.uniformSubdivision L hL).graph.deleted ∅) ≃g ((S.uniformRawGraph L).deleted ∅) := by
  unfold uniformSubdivision
  apply ofGraphIso

@[simp] theorem uniformSubdivision_vertexCount (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    (S.uniformSubdivision L hL).vertexCount = S.vertexCount+(L-1)*S.m := by
  have hc := Fintype.card_congr (S.uniformSubdivisionIso L hL).toEquiv
  change (S.uniformSubdivision L hL).vertexCount = Fintype.card (S.UniformVertex L) at hc
  rw [hc,VariableSubdivision.vertex_card]
  have hsub : L-2+1 = L-1 := by omega
  simp [uniformExtra,hsub,vertexCount,Nat.mul_comm]

@[simp] theorem uniformSubdivision_ceiling (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) :
    (S.uniformSubdivision L hL).ceiling = S.ceiling := by
  have hk : (S.k:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.k_pos)
  have hb : (S.b:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.b_pos)
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  simp only [ceiling,uniformSubdivision_m,uniformSubdivision_k,uniformSubdivision_b,Nat.cast_mul]
  field_simp

 theorem uniformSubdivision_bipartite (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L) (heven : Even L) :
    ((S.uniformSubdivision L hL).graph.deleted ∅).IsBipartite := by
  obtain ⟨color⟩ := VariableSubdivision.bipartite S.graph (S.uniformExtra L)
    (by intro e; simpa only [uniform_length S L hL] using heven)
  exact ⟨color.comp (S.uniformSubdivisionIso L hL).toHom⟩

theorem uniformSubdivision_girth (S : ScalarInstance) (L : ℕ) (hL : 2 ≤ L)
    {v} (p : ((S.uniformSubdivision L hL).graph.deleted ∅).Walk v v) (hp : p.IsCycle) :
    L ≤ p.length := by
  let e := S.uniformSubdivisionIso L hL
  have hh := VariableSubdivision.girth_lower S.graph (S.uniformExtra L) L
    (by intro e; rw [uniform_length S L hL]) (p.map e.toHom) (hp.map e.injective)
  exact hh.trans_eq (SimpleGraph.Walk.length_map e.toHom p)

#print axioms uniformSubdivision
#print axioms uniformSubdivision_ceiling
#print axioms uniformSubdivision_vertexCount
#print axioms uniformSubdivision_bipartite
#print axioms uniformSubdivision_girth

end LiLi.Generalizations.BGS.ScalarInstance
