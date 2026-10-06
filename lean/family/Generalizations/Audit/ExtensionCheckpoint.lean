import Generalizations.Audit.DependencyAudit
import Generalizations.Audit.BaseRegression
import Generalizations.Audit.FieldLinearityRegression
import Generalizations.Audit.IntegralLeafCapacity
import Generalizations.Audit.SymbolLeafCapacity
import Generalizations.Algebra.SignedShear
import Generalizations.Code.UniversalInputBase
import Generalizations.Graph.SplitDegree
import Generalizations.Graph.SplitRouting
import Generalizations.BGS.Connected
import Generalizations.BGS.Degree
import Generalizations.BGS.Routing

/-!
# Partial extension-only axiom checkpoint

This covers all imported extension declarations, including private/generated
declarations. It does not assert the missing final network-family theorem.
The independent legacy full-project audit is a separate recorded run.
-/

#audit_generalizations [
  LiLi.Generalizations.Algebra.three_signed_shears,
  LiLi.Generalizations.Algebra.eval_inverseIntegralWord,
  LiLi.Generalizations.Code.CausalIntegralCode.value_equation,
  LiLi.Generalizations.Code.CausalIntegralCode.exact_decoder,
  LiLi.Generalizations.Code.CausalIntegralCode.toBinary_shared,
  LiLi.Generalizations.BGS.exists_color_multiplicity,
  LiLi.Generalizations.BGS.tensor_noParallelEdges,
  LiLi.Generalizations.BGS.tensorPotential_strict,
  LiLi.Generalizations.BGS.tensor_connected,
  LiLi.Generalizations.BGS.tensor_distance,
  LiLi.Generalizations.BGS.tensor_routing_rate_le,
  LiLi.Generalizations.Audit.integralWordLinearMap_inverse,
  LiLi.Generalizations.Audit.IntegralLeafCapacity.source_leaf_bound,
  LiLi.Generalizations.Audit.SymbolLeafCapacity.source_leaf_bound,
  LiLi.Generalizations.Audit.exists_nonvacuous_base_witness
]

