import Generalizations.Code.NormalizedSeedData
import Generalizations.BGS.InstanceAdapter

/-! The unconditional universal counterexample seed inhabits the exact BGS scalar interface. -/
namespace LiLi.Generalizations.Code.WeightedScalarSeed
open LiLi.InputFamily LiLi.Generalizations.Graph LiLi.Generalizations.BGS
attribute [local instance] Classical.propDecidable

noncomputable def normalized (S : WeightedScalarSeed) : ScalarInstance := by
  classical
  have hterminal : Function.Injective (fun p : S.I × Bool =>
      if p.2 then S.normalSink p.1 else S.normalSource p.1) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    apply S.terminals
    cases b <;> cases c <;> simpa [normalSource,normalSink] using h
  have hleaf : ∀ p : S.I × Bool, incidenceDegree S.normalGraph
      (if p.2 then S.normalSink p.1 else S.normalSource p.1) = 1 := by
    rintro ⟨i,b⟩
    cases b
    · exact (VariableSubdivision.original_degree S.graph S.extra (S.source i)).trans (S.leaf (i,false))
    · exact (VariableSubdivision.original_degree S.graph S.extra (S.sink i)).trans (S.leaf (i,true))
  have hprivate : ∀ e : S.NormalEdge, ∃ b, S.normalGraph.endpoint e b ∉ Set.range
      (fun p : S.I × Bool => if p.2 then S.normalSink p.1 else S.normalSource p.1) := by
    intro e
    obtain ⟨b,w,hw⟩ := VariableSubdivision.private_endpoint S.graph S.extra e
    refine ⟨b,?_⟩
    rintro ⟨⟨i,c⟩,hc⟩
    change (if c then S.normalSink i else S.normalSource i) = _ at hc
    have he := hc.trans hw
    cases c <;> contradiction
  exact ScalarInstance.ofGraph S.normalGraph S.normalSource S.normalSink hterminal S.sessions_pos
    (2*S.level) (S.T*VariableSubdivisionCode.scale S.extra) (by have := S.level_pos; omega)
    (Nat.mul_pos S.T_pos (by unfold VariableSubdivisionCode.scale; omega))
    (VariableSubdivision.connected S.graph S.extra S.connected)
    (VariableSubdivision.simple S.graph S.extra)
    (VariableSubdivision.degree_le_three S.graph S.extra S.degree) hleaf hprivate S.normal_distance
    S.normalCode
    (VariableSubdivisionCode.code_edge_bijective S.code S.edge_bijective S.direction_false S.extra)
    (VariableSubdivisionCode.code_direction S.code S.edge_bijective S.direction_false S.extra)

@[simp] theorem normalized_k (S : WeightedScalarSeed) : S.normalized.k = Fintype.card S.I := rfl
@[simp] theorem normalized_m (S : WeightedScalarSeed) : S.normalized.m = Fintype.card S.NormalEdge := rfl
@[simp] theorem normalized_b (S : WeightedScalarSeed) : S.normalized.b = 2*S.level := rfl

theorem normalized_gap (S : WeightedScalarSeed) : S.normalized.ceiling < 1 := by
  have hden : (0 : ℝ) < (Fintype.card S.I : ℝ)*(2*S.level : ℕ) := by
    have hk : (0 : ℝ) < Fintype.card S.I := by exact_mod_cast S.sessions_pos
    have hb : (0 : ℝ) < (2*S.level : ℕ) := by have := S.level_pos; positivity
    exact mul_pos hk hb
  change (Fintype.card S.NormalEdge : ℝ)/((Fintype.card S.I : ℝ)*(2*S.level : ℕ)) < 1
  apply (div_lt_one hden).2
  exact_mod_cast S.normal_budget
end LiLi.Generalizations.Code.WeightedScalarSeed

namespace LiLi.Generalizations.Code
open LiLi.Generalizations.BGS

/-- All universal-code, compiler, component, metric, and subdivision dependencies are discharged. -/
theorem exists_scalar_counterexample_seed : ∃ S : ScalarInstance, S.ceiling < 1 := by
  obtain ⟨S⟩ := exists_weighted_scalar_seed
  exact ⟨S.normalized,S.normalized_gap⟩

#print axioms WeightedScalarSeed.normalized
#print axioms WeightedScalarSeed.normalized_gap
#print axioms exists_scalar_counterexample_seed
end LiLi.Generalizations.Code
