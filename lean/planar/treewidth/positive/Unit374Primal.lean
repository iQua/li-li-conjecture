import UnitMatchBridge
import UnitFlowShapeAll
import UnitFlowIndices
import UnitFlowLoads
import UnitFlowKeys
import UnitFlowRoster
import UnitFlowDemand
import Unit374Positive
import UnitStructuralCertificate

namespace ThreeFansUnit.Bipartite374
open PlanarV2

theorem checkedFlowLedger : FlowLedgerChecks :=
  ⟨checkedShape,checkedEdgeIndices,checkedLedgerWires,checkedLedgerKeys,checkedLedgerRoster,checkedLedgerDemand⟩

theorem routing_attainment : whole.feasible data data.matching 454 456 :=
  exact_integer_matching checkedFlowLedger

theorem planar_positive_with_routing_attainment :
    WidthExactlyThree supply ∧
    (∃ r : RotationData, r.physical = links.map (fun e => (e.u,e.v)) ∧
      r.vertexCount = 374 ∧ r.faceCount = 202 ∧ SphericalRotation r) ∧
    whole.feasible data data.matching 454 456 ∧
    (∀ {F : Type} [Lean.Grind.Field F] (x : Nat → F) (i : Nat), i < 60 →
      runSigned data signed x (data.program (data.outputs+i)).stage (data.outputs+i)=x i) ∧
    (∀ {W : Type} (L : Amounts W) (bit : W),
      (∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit)) → ∀ ps,
      ¬ L.feasible data ps (L.copies 2044 bit) (L.copies 2053 bit)) :=
  ⟨structuralCertificate.1,structuralCertificate.2,routing_attainment,causal_signed_gap,finite_strict_gap⟩

#print axioms routing_attainment
#print axioms planar_positive_with_routing_attainment

end ThreeFansUnit.Bipartite374
