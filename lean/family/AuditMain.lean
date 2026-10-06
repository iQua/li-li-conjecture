import Generalizations
import Generalizations.Audit.DependencyAudit
import Generalizations.Audit.FieldLinearityRegression
import Generalizations.Audit.IntegralWordLinearEquiv
import Generalizations.Audit.SymbolThroughput
import Generalizations.Audit.VectorThroughput
import Generalizations.Code.IntegralComponentTopology
import Generalizations.Code.UniversalSplitSeed
import Generalizations.BGS.PolylogGap
import Generalizations.Audit.ScalarInstanceCapacity
import Generalizations.Graph.SubdivisionGirth

/-!
# Final intended-family audit entrypoint

The audit command runs in this combined import context and checks every imported
extension declaration, including private/generated declarations. The named final
theorem constructs the seed and family without a residual construction premise.
Its alphabet quantifiers remain inside the fixed-family conclusion.

The separately preserved base checkpoint audited the original FullStatement.
Transitive dependencies of every imported extension declaration are checked
here. Axiom safety and semantic review are recorded separately; successful
elaboration must not be confused with the status of native executable linking
or a separately requested trust-zero recheck.
-/

#audit_generalizations [
  LiLi.Generalizations.BGS.simultaneous_polynomial_girth_families,
  LiLi.Generalizations.BGS.simultaneous_polynomial_girth_families_with_separation,
  LiLi.Generalizations.BGS.exists_finite_binary_counterexample,
  LiLi.Generalizations.BGS.ScalarInstance.finite_block_beats_routing,
  LiLi.Generalizations.BGS.betaFamily_finite_separation,
  LiLi.Generalizations.BGS.betaFamily_properties,
  LiLi.Generalizations.Code.exists_scalar_counterexample_seed,
  LiLi.Generalizations.Algebra.three_signed_shears,
  LiLi.Generalizations.Algebra.eval_inverseIntegralWord,
  LiLi.Generalizations.Code.CausalIntegralCode.exact_decoder,
  LiLi.Generalizations.Code.CausalIntegralCode.toBinary_shared,
  LiLi.Generalizations.Code.CausalIntegralCode.toSymbol_isFieldLinear,
  LiLi.Generalizations.Graph.Split.simple_incidence,
  LiLi.Generalizations.Graph.Split.maximum_degree_three,
  LiLi.Generalizations.Graph.Split.projectWalk_edgeUsage,
  LiLi.Generalizations.Audit.IntegralWordLinearEquiv.wordIntLinearEquiv_symm_apply,
  LiLi.Generalizations.Audit.SymbolLeafCapacity.source_leaf_bound,
  LiLi.Generalizations.Audit.SymbolThroughput.finite_integral_pipeline_above,
  LiLi.Generalizations.Audit.SymbolThroughput.fieldLinearRates_isLUB_one,
  LiLi.Generalizations.Audit.VectorThroughput.closure_vectorFieldLinearRates_eq_cube,
  LiLi.Generalizations.Code.IntegralComponentCode.source_sink_reachable,
  LiLi.Generalizations.Code.IntegralComponentCode.restrict_edge_bijective,
  LiLi.Generalizations.Code.IntegralComponentCode.restricted_degree,
  LiLi.Generalizations.Code.exists_universal_split_seed,
  LiLi.Generalizations.BGS.exists_bounded_connected_cover,
  LiLi.Generalizations.BGS.ScalarInstance.iterate_vertexCount_unbounded,
  LiLi.Generalizations.BGS.ScalarInstance.polylog_routing_bound,
  LiLi.Generalizations.BGS.ScalarInstance.field_linear_region_cube,
  LiLi.Generalizations.Graph.VariableSubdivision.simple,
  LiLi.Generalizations.Graph.VariableSubdivision.connected,
  LiLi.Generalizations.Graph.VariableSubdivision.girth_lower,
  LiLi.Generalizations.Graph.VariableSubdivision.bipartite
]

def main : IO Unit :=
  IO.println "Build-time audit checks all imported extension declarations and the unconditional simultaneous polynomial-girth family theorem."

