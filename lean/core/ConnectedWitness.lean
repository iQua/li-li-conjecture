import ComponentMetric

/-! A concrete finite connected simple shared-capacity network with a finite
exact binary-linear block protocol strictly outperforming fractional routing.
The witness records the full graph/code statement rather than a numeric proxy. -/
namespace LiLi.ConnectedWitness

open LiLi.InputFamily LiLi.ComponentCode LiLi.ComponentMetric LiLi.RoutingMetric
open scoped BigOperators

structure FiniteSeparation where
  V : Type
  E : Type
  [verticesFinite : Fintype V]
  [edgesFinite : Fintype E]
  [edgesDecidable : DecidableEq E]
  graph : EdgeGraph V E
  connected : (graph.deleted (∅ : Set E)).Connected
  simple : ∀ a b : E,
    ((graph.endpoint a false = graph.endpoint b false ∧ graph.endpoint a true = graph.endpoint b true) ∨
     (graph.endpoint a false = graph.endpoint b true ∧ graph.endpoint a true = graph.endpoint b false)) → a = b
  sessions : ℕ
  sessions_pos : 0 < sessions
  bits : ℕ
  bits_pos : 0 < bits
  duration : ℕ
  duration_pos : 0 < duration
  protocol : WireCode.BlockProtocol graph sessions bits duration
  routingBound : ℝ
  routingBound_lt : routingBound < (protocol.rate : ℝ)
  routing_rate_le : ∀ (P : Fin sessions → Type) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (fun e => graph.endpoint e false) (fun e => graph.endpoint e true)
      (protocol.sessionSource i) (protocol.sessionSink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ),
    (∀ i p, 0 ≤ flow i p) → (∀ i, r ≤ ∑ p, flow i p) →
    (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) → r ≤ routingBound
  beats_routing : ∀ (P : Fin sessions → Type) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (fun e => graph.endpoint e false) (fun e => graph.endpoint e true)
      (protocol.sessionSource i) (protocol.sessionSink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ),
    (∀ i p, 0 ≤ flow i p) → (∀ i, r ≤ ∑ p, flow i p) →
    (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) → r < (protocol.rate : ℝ)

attribute [instance] FiniteSeparation.verticesFinite FiniteSeparation.edgesFinite
  FiniteSeparation.edgesDecidable

/-- A metric certificate plus a real protocol yields a connected witness by
actual component selection and protocol restriction, preserving its rate. -/
noncomputable def fromCertificate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {K B duration : ℕ}
    (D : WireCode.BlockProtocol G K B duration) (hB : 0 < B) (hT : 0 < duration)
    (simple : ∀ a b : E,
      ((G.endpoint a false = G.endpoint b false ∧ G.endpoint a true = G.endpoint b true) ∨
       (G.endpoint a false = G.endpoint b true ∧ G.endpoint a true = G.endpoint b false)) → a = b)
    (pairs_connected : ∀ i,
      (G.deleted (∅ : Set E)).Reachable (D.sessionSource i) (D.sessionSink i))
    (ell : E → ℤ) (dist : Fin K → ℝ)
    (hell : ∀ e, 0 ≤ ell e) (hdist : ∀ i, 0 ≤ dist i)
    (hpaths : ∀ i, ∀ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true)
      (D.sessionSource i) (D.sessionSink i), dist i ≤ (p.length ell : ℝ))
    (hgap : (∑ e, (ell e : ℝ)) < (D.rate : ℝ) * ∑ i, dist i) : FiniteSeparation := by
  classical
  let hex := exists_root_surplus G D.sessionSource ell dist (D.rate : ℝ) hell hgap
  let root := Classical.choose hex
  have hroot := Classical.choose_spec hex
  let A := component G root
  have inside : ∀ i, A (D.sessionSource i) → A (D.sessionSink i) :=
    fun i hi => hi.trans (pairs_connected i)
  let R := blockProtocol D A (component_closed G root) inside
  have hroot' : (∑ e : Edge (G := G) A, (ell e.1 : ℝ)) <
      (D.rate : ℝ) * ∑ i : SelectedSession D A, dist i.1 := by
    calc
      _ = ∑ e : E, if A (G.endpoint e false) then (ell e : ℝ) else 0 :=
        sum_subtype_ite (fun e : E => A (G.endpoint e false)) (fun e => (ell e : ℝ))
      _ < (D.rate : ℝ) * ∑ i : Fin K, if A (D.sessionSource i) then dist i else 0 := hroot
      _ = (D.rate : ℝ) * ∑ i : SelectedSession D A, dist i.1 :=
        congrArg (fun z : ℝ => (D.rate : ℝ)*z)
          (sum_subtype_ite (fun i : Fin K => A (D.sessionSource i)) dist).symm
  have hK : 0 < Fintype.card (SelectedSession D A) := by
    by_contra hn
    have hz : Fintype.card (SelectedSession D A) = 0 := by omega
    haveI : IsEmpty (SelectedSession D A) := Fintype.card_eq_zero_iff.mp hz
    have hQ : (0 : ℝ) ≤ ∑ e : Edge (G := G) A, (ell e.1 : ℝ) :=
      Finset.sum_nonneg (fun e _ => by exact_mod_cast hell e.1)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hroot'
    exact (not_lt_of_ge hQ) hroot'
  have hQ0 : (0 : ℝ) ≤ ∑ e : Edge (G := G) A, (ell e.1 : ℝ) :=
    Finset.sum_nonneg (fun e _ => by exact_mod_cast hell e.1)
  have hH0 : (0 : ℝ) ≤ ∑ i : SelectedSession D A, dist i.1 :=
    Finset.sum_nonneg (fun i _ => hdist i.1)
  have hH : (0 : ℝ) < ∑ i : SelectedSession D A, dist i.1 := by
    by_contra hn
    have he := le_antisymm (not_lt.mp hn) hH0
    rw [he,mul_zero] at hroot'
    exact (not_lt_of_ge hQ0) hroot'
  let bound : ℝ := (∑ e : Edge (G := G) A, (ell e.1 : ℝ)) /
    (∑ i : SelectedSession D A, dist i.1)
  have hboundLt : bound < (R.rate : ℝ) := (div_lt_iff₀ hH).2 hroot'
  refine {
    V := Vertex A
    E := Edge (G := G) A
    graph := graph A (component_closed G root)
    connected := component_graph_connected G root
    simple := restricted_simple G A (component_closed G root) simple
    sessions := Fintype.card (SelectedSession D A)
    sessions_pos := hK
    bits := B
    bits_pos := hB
    duration := duration
    duration_pos := hT
    protocol := R
    routingBound := bound
    routingBound_lt := hboundLt
    routing_rate_le := ?_
    beats_routing := ?_ }
  · intro P inst route flow r hf hd hc
    exact (le_div_iff₀ hH).2 (restricted_routing_bound D A (component_closed G root) inside
      ell dist hell hdist hpaths P route flow r hf hd hc)
  · intro P inst route flow r hf hd hc
    have h := restricted_rate_lt D A (component_closed G root) inside
      ell dist hell hdist hpaths (D.rate : ℝ) hroot' P route flow r hf hd hc
    exact h

#print axioms fromCertificate

end LiLi.ConnectedWitness
