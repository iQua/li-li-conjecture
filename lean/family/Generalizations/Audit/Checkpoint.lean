import LiLi
import AuditSupport
import Generalizations.Audit.DependencyAudit
import Generalizations.Audit.BaseRegression
import Generalizations.Audit.FieldLinearityRegression
import Generalizations.Algebra.SignedShear
import Generalizations.Code.IntegralCausalCode
import Generalizations.BGS.Incidence
import Generalizations.BGS.TensorGraph

/-!
# Checked partial checkpoint

This audits the original project and every imported extension declaration.
It is a partial checkpoint. The fully instantiated universal/BGS theorem has
not yet been implemented and is not asserted here.
-/

#audit_project

#audit_generalizations [
  LiLi.Generalizations.Algebra.three_signed_shears,
  LiLi.Generalizations.Algebra.eval_inverseIntegralWord,
  LiLi.Generalizations.Code.CausalIntegralCode.value_equation,
  LiLi.Generalizations.Code.CausalIntegralCode.exact_decoder,
  LiLi.Generalizations.Code.CausalIntegralCode.toBinary_shared,
  LiLi.Generalizations.BGS.exists_color_multiplicity,
  LiLi.Generalizations.BGS.tensor_noParallelEdges,
  LiLi.Generalizations.BGS.tensorPotential_strict,
  LiLi.Generalizations.Audit.integralWordLinearMap_inverse,
  LiLi.Generalizations.Audit.exists_nonvacuous_base_witness
]

