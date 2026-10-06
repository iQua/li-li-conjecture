import Generalizations.BGS.AmplificationArithmetic
import Generalizations.Audit.VectorThroughput

/-!
Actual coding capacities of scalar instances, including every constructed
BGS iterate. The graph, scalar integer code and pipeline are chosen before
the finite abelian alphabet or finite field. No pipeline-existence premise
remains in these adapters.
-/
namespace LiLi.Generalizations.BGS.ScalarInstance
open LiLi.Generalizations.Code LiLi.Generalizations.Audit

noncomputable def sourceCut (S : ScalarInstance) (i : Fin S.k) : Fin S.m :=
  (S.leafPorts.port (i,false)).1

theorem sourceCut_sole (S : ScalarInstance) (i : Fin S.k) (e : Fin S.m) (b : Bool)
    (h : S.graph.endpoint e b = Sum.inl (i,false)) : e = S.sourceCut i :=
  congrArg Prod.fst (S.leafPorts.unique (i,false) e b h)

theorem terminal_away (S : ScalarInstance) (i : Fin S.k) :
    (Sum.inl (i,true) : S.Vertex) ≠ Sum.inl (i,false) := by simp

theorem integralPipelineFamily (S : ScalarInstance) :
    SymbolThroughput.IntegralPipelineFamily S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) S.T := by
  intro B hB
  exact ⟨(S.blockProtocol B hB).code⟩

variable (S : ScalarInstance)
variable {A : Type*} [AddCommGroup A] [Fintype A] [Nontrivial A]

theorem symbol_capacity_one :
    IsLUB (SymbolThroughput.symbolRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A) 1 := by
  let i : Fin S.k := ⟨0,S.k_pos⟩
  exact SymbolThroughput.symbolRates_isLUB_one S.graph _ _ i (S.sourceCut i)
    (S.sourceCut_sole i) (S.terminal_away i) S.T S.integralPipelineFamily

theorem symbol_region_cube :
    closure (VectorThroughput.vectorSymbolRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A) =
        VectorThroughput.unitCube :=
  VectorThroughput.closure_vectorSymbolRates_eq_cube S.graph _ _
    S.sourceCut S.sourceCut_sole S.terminal_away S.T S.integralPipelineFamily

variable {F : Type*} [Field F] [Fintype F]

theorem field_linear_capacity_one :
    IsLUB (SymbolThroughput.fieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) 1 := by
  let i : Fin S.k := ⟨0,S.k_pos⟩
  exact SymbolThroughput.fieldLinearRates_isLUB_one S.graph _ _ i (S.sourceCut i)
    (S.sourceCut_sole i) (S.terminal_away i) S.T S.integralPipelineFamily

theorem field_linear_region_cube :
    closure (VectorThroughput.vectorFieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) =
        VectorThroughput.unitCube :=
  VectorThroughput.closure_vectorFieldLinearRates_eq_cube S.graph _ _
    S.sourceCut S.sourceCut_sole S.terminal_away S.T S.integralPipelineFamily

#print axioms symbol_capacity_one
#print axioms symbol_region_cube
#print axioms field_linear_capacity_one
#print axioms field_linear_region_cube
end LiLi.Generalizations.BGS.ScalarInstance
