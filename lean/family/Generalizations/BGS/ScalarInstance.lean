import Generalizations.BGS.PrivateEndpoints
import Generalizations.BGS.ScalarCode
import Generalizations.BGS.Connected
import Generalizations.BGS.Routing
import Generalizations.BGS.QuantitativeCover

/-!
# Actual scalar instances and the self-tensor construction

This is a reduction from a concrete finite scalar seed. It does not assume
that a seed counterexample exists. Every instance contains an actual graph,
actual universal integer code and ordinary undirected distance certificate.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily LiLi.Generalizations.Code

structure ScalarInstance where
  k : ℕ
  m : ℕ
  b : ℕ
  T : ℕ
  k_pos : 0 < k
  m_pos : 0 < m
  b_pos : 0 < b
  T_pos : 0 < T
  W : Type
  fintypeW : Fintype W
  graph : EdgeGraph ((Fin k × Bool) ⊕ W) (Fin m)
  connected : (graph.deleted ∅).Connected
  simple : NoParallelEdges graph
  degree : ∀ v, incidenceDegree graph v ≤ 3
  leaf : ∀ t, incidenceDegree graph (Sum.inl t) = 1
  privateEnd : ∀ e, ∃ a w, graph.endpoint e a = Sum.inr w
  distance : graph.OwnPairDistanceAtLeast ∅
    (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) b
  code : CausalIntegralCode graph (fun i => Sum.inl (i,false))
    (fun i => Sum.inl (i,true)) T
  edge_bijective : Function.Bijective code.edge
  direction_false : ∀ e, code.direction e = false

attribute [instance] ScalarInstance.fintypeW

namespace ScalarInstance

abbrev Vertex (S : ScalarInstance) := (Fin S.k × Bool) ⊕ S.W

noncomputable def leafPorts (S : ScalarInstance) : BoundaryLeafPorts S.graph :=
  BoundaryLeafPorts.ofDegreeOne S.graph S.leaf

theorem two_k_le_m (S : ScalarInstance) : 2*S.k ≤ S.m := by
  simpa using BoundaryLeafPorts.terminals_le_edges S.graph S.privateEnd S.leafPorts

theorem k_le_m (S : ScalarInstance) : S.k ≤ S.m := by have := S.two_k_le_m; omega

noncomputable def tensorStep (S : ScalarInstance) (C : ColoredCover S.m S.k)
    (hc : C.graph.Connected) (hg : C.GirthAtLeast (2*(S.b*S.b))) : ScalarInstance := by
  classical
  let V := TensorVertex C S.Vertex S.W
  let E := TensorEdge C (Fin S.m)
  let I := Fin C.nLeft × Fin S.k
  let G := tensorGraph C S.graph S.graph
  let terminal : I × Bool → V := fun p => Sum.inl (p.1.1,Sum.inl (p.1.2,p.2))
  have ht : Function.Injective terminal := by
    rintro ⟨⟨l,i⟩,b⟩ ⟨⟨r,j⟩,c⟩ h
    have h₁ := Sum.inl.inj h
    have hl : l = r := congrArg (fun z : Fin C.nLeft × S.Vertex => z.1) h₁
    have h₂ : (i,b) = (j,c) := Sum.inl.inj
      (congrArg (fun z : Fin C.nLeft × S.Vertex => z.2) h₁)
    exact Prod.ext (Prod.ext hl (congrArg (fun z : Fin S.k × Bool => z.1) h₂)) (congrArg (fun z : Fin S.k × Bool => z.2) h₂)
  let D := scalarTensorCode C S.graph S.graph (fun i => Sum.inl (i,false))
    (fun i => Sum.inl (i,true)) S.code S.code S.edge_bijective S.direction_false S.edge_bijective.1
  have hD : Function.Bijective D.edge := scalarTensorCode_edge_bijective C S.graph S.graph
    (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) S.code S.code
    S.edge_bijective S.direction_false S.edge_bijective.1 S.edge_bijective.2
  have hdir : ∀ e, D.direction e = false := scalarTensorCode_direction_false C S.graph S.graph
    (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) S.code S.code
    S.edge_bijective S.direction_false S.edge_bijective.1 S.direction_false
  have hconn : (G.deleted ∅).Connected :=
    tensor_connected C S.graph S.graph S.connected S.connected hc
  have hsimp : NoParallelEdges G := tensor_noParallelEdges C S.graph S.graph S.simple S.privateEnd
  have hdegree : ∀ v, incidenceDegree G v ≤ 3 := tensor_degree_bound C S.graph S.graph
    S.leafPorts 3 S.degree (fun w => S.degree (Sum.inr w))
  have hleaf : ∀ t, incidenceDegree G (terminal t) = 1 := by
    rintro ⟨⟨l,i⟩,b⟩
    exact tensor_outer_leaf C S.graph S.graph S.leafPorts l (Sum.inl (i,b)) (S.leaf (i,b))
  have hpriv : ∀ e : E, ∃ a, G.endpoint e a ∉ Set.range terminal := by
    rintro ⟨r,e⟩
    obtain ⟨a,w,ha⟩ := S.privateEnd e
    refine ⟨a,?_⟩
    rintro ⟨⟨⟨l,i⟩,b⟩,h⟩
    change Sum.inl (l,Sum.inl (i,b)) = innerEmbedding C S.graph.endpoint r (S.graph.endpoint e a) at h
    rw [ha] at h
    contradiction
  have hdist : G.OwnPairDistanceAtLeast ∅
      (fun i => terminal (i,false)) (fun i => terminal (i,true)) (S.b*S.b) :=
    tensor_distance C S.graph S.graph S.b S.b (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) S.distance S.distance hg
  let G' := canonicalGraph terminal ht G
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let D' := canonicalCode terminal ht D
  exact {
    k := Fintype.card I
    m := Fintype.card E
    b := S.b*S.b
    T := S.T*S.T
    k_pos := by simpa [I] using Nat.mul_pos C.left_nonempty S.k_pos
    m_pos := by simpa [E,TensorEdge] using Nat.mul_pos C.right_nonempty S.m_pos
    b_pos := Nat.mul_pos S.b_pos S.b_pos
    T_pos := Nat.mul_pos S.T_pos S.T_pos
    W := Nonterminal terminal
    fintypeW := inferInstance
    graph := edgeRelabelGraph G' σ
    connected := edgeRelabel_connected G' σ (canonical_connected terminal ht G hconn)
    simple := edgeRelabel_simple G' σ (canonical_simple terminal ht G hsimp)
    degree := fun v => by
      rw [edgeRelabel_degree,canonical_degree]
      exact hdegree _
    leaf := fun t => by
      rw [edgeRelabel_degree,canonical_degree]
      exact hleaf ((Fintype.equivFin I).symm t.1,t.2)
    privateEnd := fun e => canonical_private_endpoint terminal ht G hpriv (σ e)
    distance := edgeRelabel_distance G' σ _ _ (S.b*S.b)
      (canonical_distance terminal ht G (S.b*S.b) hdist)
    code := edgeRelabelCode G' σ D'
    edge_bijective := edgeRelabelCode_bijective G' σ D' (canonicalCode_edge_bijective terminal ht D hD)
    direction_false := edgeRelabelCode_direction G' σ D' (canonicalCode_direction_false terminal ht D hdir) }

@[simp] theorem tensorStep_k (S : ScalarInstance) (C : ColoredCover S.m S.k)
    (hc : C.graph.Connected) (hg : C.GirthAtLeast (2*(S.b*S.b))) :
    (S.tensorStep C hc hg).k = C.nLeft*S.k := by
  change Fintype.card (Fin C.nLeft × Fin S.k) = _
  simp

@[simp] theorem tensorStep_m (S : ScalarInstance) (C : ColoredCover S.m S.k)
    (hc : C.graph.Connected) (hg : C.GirthAtLeast (2*(S.b*S.b))) :
    (S.tensorStep C hc hg).m = C.nRight*S.m := by
  change Fintype.card (Fin C.nRight × Fin S.m) = _
  simp

@[simp] theorem tensorStep_b (S : ScalarInstance) (C : ColoredCover S.m S.k)
    (hc : C.graph.Connected) (hg : C.GirthAtLeast (2*(S.b*S.b))) :
    (S.tensorStep C hc hg).b = S.b*S.b := rfl

@[simp] theorem tensorStep_T (S : ScalarInstance) (C : ColoredCover S.m S.k)
    (hc : C.graph.Connected) (hg : C.GirthAtLeast (2*(S.b*S.b))) :
    (S.tensorStep C hc hg).T = S.T*S.T := rfl

noncomputable def chosenCover (S : ScalarInstance) : ColoredCover S.m S.k :=
  Classical.choose (exists_bounded_connected_cover S.m S.k (2*(S.b*S.b)) S.m_pos S.k_pos)

theorem chosenCover_spec (S : ScalarInstance) :
    S.chosenCover.graph.Connected ∧ S.chosenCover.GirthAtLeast (2*(S.b*S.b)) ∧
      S.chosenCover.nLeft ≤ S.k*(2*(max S.m S.k+1)^(2*(S.b*S.b))+1) ∧
      S.chosenCover.nRight ≤ S.m*(2*(max S.m S.k+1)^(2*(S.b*S.b))+1) :=
  Classical.choose_spec (exists_bounded_connected_cover S.m S.k (2*(S.b*S.b)) S.m_pos S.k_pos)

noncomputable def amplify (S : ScalarInstance) : ScalarInstance :=
  S.tensorStep S.chosenCover S.chosenCover_spec.1 S.chosenCover_spec.2.1

noncomputable def iterate (S : ScalarInstance) : ℕ → ScalarInstance
  | 0 => S
  | n+1 => (S.iterate n).amplify

#print axioms tensorStep
#print axioms amplify
#print axioms iterate

end ScalarInstance
end LiLi.Generalizations.BGS
