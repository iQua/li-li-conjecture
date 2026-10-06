import ComponentCode
import RoutingMetric

/-! Inherited metric certificates select an actual connected component whose
restricted block protocol still beats every fractional routing rate. -/
namespace LiLi.ComponentMetric

open LiLi.InputFamily LiLi.ComponentCode LiLi.RoutingMetric
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem sum_subtype_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) : (∑ a : {a // p a}, f a.1) = ∑ a, if p a then f a else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f, Finset.sum_filter]

theorem exists_label_surplus {K I E : Type*} [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype E] (si : I → K) (ee : E → K) (dist : I → ℝ)
    (cost : E → ℝ) (theta : ℝ)
    (h : (∑ e, cost e) < theta * ∑ i, dist i) :
    ∃ c : K, (∑ e, if ee e = c then cost e else 0) <
      theta * ∑ i, if si i = c then dist i else 0 := by
  have hQ : (∑ c : K, ∑ e, if ee e = c then cost e else 0) = ∑ e, cost e := by
    rw [Finset.sum_comm]; simp
  have hH : (∑ c : K, theta * ∑ i, if si i = c then dist i else 0) = theta * ∑ i, dist i := by
    rw [← Finset.mul_sum, Finset.sum_comm]; simp
  apply positive_component
  rw [hQ,hH]
  exact h

section RootSelection
variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  (G : EdgeGraph V E) (source : I → V)

/-- The selected label contains a source, hence can be represented by an actual
root vertex; no abstract positive component is assumed. -/
theorem exists_root_surplus (ell : E → ℤ) (dist : I → ℝ) (theta : ℝ)
    (hell : ∀ e, 0 ≤ ell e)
    (h : (∑ e, (ell e : ℝ)) < theta * ∑ i, dist i) :
    ∃ root : V,
      (∑ e, if component G root (G.endpoint e false) then (ell e : ℝ) else 0) <
      theta * ∑ i, if component G root (source i) then dist i else 0 := by
  classical
  let H := G.deleted (∅ : Set E)
  letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let label := H.connectedComponentMk
  obtain ⟨c,hc⟩ := exists_label_surplus (fun i => label (source i))
    (fun e => label (G.endpoint e false)) dist (fun e => (ell e : ℝ)) theta h
  have hQ0 : (0 : ℝ) ≤ ∑ e, if label (G.endpoint e false) = c then (ell e : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro e he
    split_ifs
    · exact_mod_cast hell e
    · exact le_rfl
  have hs : ∃ i, label (source i) = c := by
    by_contra hn
    push Not at hn
    have hz : (∑ i, if label (source i) = c then dist i else 0) = 0 := by simp [hn]
    rw [hz,mul_zero] at hc
    exact (not_lt_of_ge hQ0) hc
  obtain ⟨i,hi⟩ := hs
  refine ⟨source i, ?_⟩
  have heq (v : V) : component G (source i) v ↔ label v = c := by
    rw [← hi]
    change H.Reachable (source i) v ↔ H.connectedComponentMk v = H.connectedComponentMk (source i)
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
  simpa only [heq] using hc

end RootSelection

section Restriction
variable {V E : Type*} {G : EdgeGraph V E}
  (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))

def forgetWalk : {u v : Vertex A} →
    UWalk (fun e => (graph A closed).endpoint e false) (fun e => (graph A closed).endpoint e true) u v →
      UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u.1 v.1
  | _,_,.nil _ => .nil _
  | _,_,.forward e p => .forward e.1 (forgetWalk p)
  | _,_,.backward e p => .backward e.1 (forgetWalk p)

theorem forgetWalk_length (ell : E → ℤ) {u v : Vertex A}
    (p : UWalk (fun e => (graph A closed).endpoint e false)
      (fun e => (graph A closed).endpoint e true) u v) :
    (forgetWalk A closed p).length ell = p.length (fun e => ell e.1) := by
  induction p with
  | nil => rfl
  | forward e p ih => exact congrArg (fun z : ℤ => ell e.1+z) ih
  | backward e p ih => exact congrArg (fun z : ℤ => ell e.1+z) ih

end Restriction

section Protocol
variable {V E : Type*} [Fintype E] [DecidableEq E]
  {G : EdgeGraph V E} {K B duration : ℕ}
  (D : WireCode.BlockProtocol G K B duration)
  (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))
  (inside : ∀ i, A (D.sessionSource i) → A (D.sessionSink i))

/-- Inherited route lower bounds and capacities are evaluated on the actual
restricted graph and its reindexed macro-session set. -/
theorem restricted_routing_bound (ell : E → ℤ) (dist : Fin K → ℝ)
    (hell : ∀ e, 0 ≤ ell e) (hdist : ∀ i, 0 ≤ dist i)
    (hpaths : ∀ i, ∀ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true)
      (D.sessionSource i) (D.sessionSink i), dist i ≤ (p.length ell : ℝ))
    (P : Fin (Fintype.card (SelectedSession D A)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i →
      UWalk (fun e => (graph A closed).endpoint e false) (fun e => (graph A closed).endpoint e true)
        ((blockProtocol D A closed inside).sessionSource i)
        ((blockProtocol D A closed inside).sessionSink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hflow : ∀ i p, 0 ≤ flow i p) (hdemand : ∀ i, r ≤ ∑ p, flow i p)
    (hcapacity : ∀ e : Edge (G := G) A,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * (∑ i : SelectedSession D A, dist i.1) ≤ ∑ e : Edge (G := G) A, (ell e.1 : ℝ) := by
  let R := blockProtocol D A closed inside
  have h := undirected_fractional_duality
    (fun e => (graph A closed).endpoint e false) (fun e => (graph A closed).endpoint e true)
    R.sessionSource R.sessionSink P route flow (fun e => ell e.1) (fun _ => 1)
    (fun i => dist (selectedAt D A i).1) r hflow (fun e => hell e.1)
    (fun i => hdist _) hdemand
    (by
      intro i p
      have hp := hpaths (selectedAt D A i).1 (forgetWalk A closed (route i p))
      exact hp.trans_eq (congrArg (fun z : ℤ => (z : ℝ))
        (forgetWalk_length A closed ell (route i p))))
    hcapacity
  have hs : (∑ i : Fin (Fintype.card (SelectedSession D A)), dist (selectedAt D A i).1) =
      ∑ i : SelectedSession D A, dist i.1 :=
    Fintype.sum_equiv (selectedAt D A) _ _ (fun _ => rfl)
  simpa only [hs, mul_one] using h

theorem restricted_rate_lt (ell : E → ℤ) (dist : Fin K → ℝ)
    (hell : ∀ e, 0 ≤ ell e) (hdist : ∀ i, 0 ≤ dist i)
    (hpaths : ∀ i, ∀ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true)
      (D.sessionSource i) (D.sessionSink i), dist i ≤ (p.length ell : ℝ))
    (theta : ℝ)
    (hgap : (∑ e : Edge (G := G) A, (ell e.1 : ℝ)) < theta * ∑ i : SelectedSession D A, dist i.1)
    (P : Fin (Fintype.card (SelectedSession D A)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i →
      UWalk (fun e => (graph A closed).endpoint e false) (fun e => (graph A closed).endpoint e true)
        ((blockProtocol D A closed inside).sessionSource i)
        ((blockProtocol D A closed inside).sessionSink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hflow : ∀ i p, 0 ≤ flow i p) (hdemand : ∀ i, r ≤ ∑ p, flow i p)
    (hcapacity : ∀ e : Edge (G := G) A,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) : r < theta := by
  have hbound := restricted_routing_bound D A closed inside ell dist hell hdist hpaths
    P route flow r hflow hdemand hcapacity
  have hQ : (0 : ℝ) ≤ ∑ e : Edge (G := G) A, (ell e.1 : ℝ) := by
    exact Finset.sum_nonneg (fun e _ => by exact_mod_cast hell e.1)
  have hH0 : (0 : ℝ) ≤ ∑ i : SelectedSession D A, dist i.1 :=
    Finset.sum_nonneg (fun i _ => hdist i.1)
  have hH : (0 : ℝ) < ∑ i : SelectedSession D A, dist i.1 := by
    by_contra hn
    have he : (∑ i : SelectedSession D A, dist i.1) = 0 := le_antisymm (not_lt.mp hn) hH0
    rw [he,mul_zero] at hgap
    exact (not_lt_of_ge hQ) hgap
  exact (mul_lt_mul_iff_left₀ hH).mp (hbound.trans_lt hgap)

end Protocol

#print axioms exists_root_surplus
#print axioms restricted_routing_bound
#print axioms restricted_rate_lt

end LiLi.ComponentMetric
