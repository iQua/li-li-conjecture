import Generalizations.Code.WeightedScalarSeed

/-! An actual positive-surplus connected component of the constructed universal split seed. -/
namespace LiLi.Generalizations.Code
open LiLi.InputFamily LiLi.RoutingMetric LiLi.ComponentCode
open LiLi.Generalizations.Graph LiLi.Generalizations.BGS
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace UniversalSplitSeed

theorem exists_positive_component (S : UniversalSplitSeed) :
    ∃ root : Split.Vertex S.circuit,
      (∑ e : {e : Split.Edge S.circuit //
        component (Split.graph S.circuit) root (Split.tail S.circuit e)}, S.ell e.val) <
      ∑ i : {i : Fin S.N // component (Split.graph S.circuit) root (Split.input S.circuit i)}, S.dist i.val := by
  classical
  have hs : (∑ e, (S.ell e : ℝ)) < (1 : ℝ)*∑ i, (S.dist i : ℝ) := by
    simpa only [one_mul] using (show (∑ e, (S.ell e : ℝ)) < ∑ i, (S.dist i : ℝ) by exact_mod_cast S.surplus)
  obtain ⟨root,hr⟩ := LiLi.ComponentMetric.exists_root_surplus (Split.graph S.circuit)
    (Split.input S.circuit) S.ell (fun i => (S.dist i : ℝ)) 1 S.ell_nonneg hs
  refine ⟨root,?_⟩
  have hh :
      (∑ e : {e : Split.Edge S.circuit //
        component (Split.graph S.circuit) root (Split.tail S.circuit e)}, (S.ell e.val : ℝ)) <
      ∑ i : {i : Fin S.N // component (Split.graph S.circuit) root (Split.input S.circuit i)}, (S.dist i.val : ℝ) := by
    rw [LiLi.ComponentMetric.sum_subtype_ite
      (fun e => component (Split.graph S.circuit) root (Split.tail S.circuit e))
      (fun e => (S.ell e : ℝ)), LiLi.ComponentMetric.sum_subtype_ite
      (fun i => component (Split.graph S.circuit) root (Split.input S.circuit i))
      (fun i => (S.dist i : ℝ))]
    simp only [one_mul] at hr
    convert hr using 1 <;> apply Finset.sum_congr rfl <;> intro x hx <;> congr 1
  exact_mod_cast hh

noncomputable def connectedSeed (S : UniversalSplitSeed) : WeightedScalarSeed := by
  classical
  let S := S.positive
  let G := Split.graph S.circuit
  let root := Classical.choose S.exists_positive_component
  let A := component G root
  have closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true) := component_closed G root
  have inside : ∀ i, A (Split.input S.circuit i) → A (Split.output S.circuit (S.perm i)) :=
    IntegralComponentCode.source_sink_inside S.scalarCode A closed
  let C := IntegralComponentCode.restrict S.scalarCode A closed inside
  have ht : Function.Injective (fun p : Fin S.N × Bool =>
      if p.2 then Split.output S.circuit (S.perm p.1) else Split.input S.circuit p.1) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp_all [Split.input,Split.output]
  refine {
    V := Vertex A
    E := Edge (G := G) A
    I := Input (source := Split.input S.circuit) A
    fintypeV := inferInstance
    fintypeE := inferInstance
    fintypeI := inferInstance
    decidableI := inferInstance
    graph := graph A closed
    source := restrictedSource A
    sink := restrictedSink A inside
    terminals := IntegralComponentCode.restricted_terminals_injective A inside ht
    T := 1+2*S.M
    T_pos := by omega
    code := C
    edge_bijective := IntegralComponentCode.restrict_edge_bijective S.scalarCode A closed inside
      S.scalarCode_edge_bijective
    direction_false := IntegralComponentCode.restrict_direction S.scalarCode A closed inside S.scalarCode_direction
    connected := component_graph_connected G root
    degree := ?_
    leaf := ?_
    ell := fun e => S.ell e.val
    ell_pos := ?_
    dist := fun i => S.dist i.val
    dist_nonneg := fun i => S.dist_nonneg i.val
    paths := ?_
    surplus := Classical.choose_spec S.exists_positive_component }
  · intro v
    rw [IntegralComponentCode.restricted_degree]
    exact (WeightedScalarSeed.split_degree_eq S.circuit v.val).trans_le
      (Split.maximum_degree_three S.circuit v.val)
  · rintro ⟨i,b⟩
    cases b
    · rw [IntegralComponentCode.restricted_degree,WeightedScalarSeed.split_degree_eq]
      exact Split.input_is_leaf S.circuit i.val
    · rw [IntegralComponentCode.restricted_degree,WeightedScalarSeed.split_degree_eq]
      exact Split.output_is_leaf S.circuit (S.perm i.val)
  · intro e
    exact UniversalSplitSeed.positive_lengths _ e.val
  · intro i p
    have h := S.paths i.val (LiLi.ComponentMetric.forgetWalk A closed p)
    exact h.trans_eq (LiLi.ComponentMetric.forgetWalk_length A closed S.ell p)
end UniversalSplitSeed

/-- Actual connected code and positive metric certificate, with all seed inputs discharged. -/
theorem exists_weighted_scalar_seed : Nonempty WeightedScalarSeed := by
  obtain ⟨S⟩ := exists_universal_split_seed
  exact ⟨S.connectedSeed⟩

#print axioms UniversalSplitSeed.connectedSeed
#print axioms exists_weighted_scalar_seed
end LiLi.Generalizations.Code
