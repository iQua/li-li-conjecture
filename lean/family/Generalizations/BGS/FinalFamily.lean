import Generalizations.BGS.UniformSubdivision
import Generalizations.Code.NormalizedSeed
import Generalizations.Audit.ScalarInstanceCapacity

/-!
# Unconditional simultaneous amplified family

The concrete integer seed is constructed before every alphabet and before
beta. For each 0 < beta < 1 the same resulting graph family is connected,
simple, unit-capacity, subcubic and leaf-terminal; it is bipartite, has every
cycle at least vertexCount^beta, and has a positive polylogarithmic routing
separation. Coding capacity one and the full unit-cube closure hold over
all finite fields and all nontrivial finite abelian groups on that same family.
-/

namespace LiLi.Generalizations.BGS

open LiLi.Generalizations.Code LiLi.Generalizations.Audit

namespace ScalarInstance

noncomputable def betaLength (S : ScalarInstance) (β : ℝ) (n : ℕ) : ℕ :=
  SubdivisionArithmetic.subdivisionLength (S.iterate n).vertexCount β

theorem betaLength_ge_two (S : ScalarInstance) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    2 ≤ S.betaLength β n :=
  (SubdivisionArithmetic.subdivisionLength_bounds (S.iterate n).vertexCount_pos hβ hβ1).1

noncomputable def betaFamily (S : ScalarInstance) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) : ScalarInstance :=
  (S.iterate n).uniformSubdivision (S.betaLength β n) (S.betaLength_ge_two hβ hβ1 n)

noncomputable def betaConstant (S : ScalarInstance) (β : ℝ) : ℝ :=
  (SubdivisionArithmetic.logSizeFactor (SubdivisionArithmetic.sizeConstant β)
    (SubdivisionArithmetic.sizePower β))^S.gapExponent

theorem betaConstant_pos (S : ScalarInstance) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    0 < S.betaConstant β :=
  Real.rpow_pos_of_pos (SubdivisionArithmetic.logSizeFactor_pos
    (SubdivisionArithmetic.sizeConstant_ge_one hβ hβ1) (SubdivisionArithmetic.sizePower_ge_one hβ hβ1)) _

@[simp] theorem betaFamily_ceiling (S : ScalarInstance) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    (S.betaFamily β hβ hβ1 n).ceiling = (S.iterate n).ceiling :=
  (S.iterate n).uniformSubdivision_ceiling _ _

@[simp] theorem betaFamily_vertexCount (S : ScalarInstance) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    (S.betaFamily β hβ hβ1 n).vertexCount = SubdivisionArithmetic.subdivisionSize
      (S.iterate n).vertexCount (S.iterate n).m (S.betaLength β n) :=
  (S.iterate n).uniformSubdivision_vertexCount _ _

theorem betaFamily_unbounded (S : ScalarInstance) (hgap : S.ceiling < 1)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (N : ℕ) :
    N < (S.betaFamily β hβ hβ1 N).vertexCount := by
  have h := S.iterate_vertexCount_unbounded hgap N
  rw [betaFamily_vertexCount]
  dsimp [SubdivisionArithmetic.subdivisionSize]
  omega

theorem betaFamily_bipartite (S : ScalarInstance) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ((S.betaFamily β hβ hβ1 n).graph.deleted ∅).IsBipartite :=
  (S.iterate n).uniformSubdivision_bipartite _ _ (SubdivisionArithmetic.subdivisionLength_even _ β)

theorem betaFamily_girth (S : ScalarInstance) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {v} (p : ((S.betaFamily β hβ hβ1 n).graph.deleted ∅).Walk v v) (hp : p.IsCycle) :
    ((S.betaFamily β hβ hβ1 n).vertexCount : ℝ)^β ≤ p.length := by
  have hpow := SubdivisionArithmetic.subdivisionSize_power_le_length
    (S.iterate n).vertexCount_pos (S.iterate n).two_m_le_three_vertices hβ hβ1
  have hg := (S.iterate n).uniformSubdivision_girth (S.betaLength β n)
    (S.betaLength_ge_two hβ hβ1 n) p hp
  rw [betaFamily_vertexCount]
  exact hpow.trans (by exact_mod_cast hg)

theorem betaFamily_routing (S : ScalarInstance) (hgap : S.ceiling < 1)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) (r : ℝ)
    (hroute : (S.betaFamily β hβ hβ1 n).RoutingFeasible r) :
    r*(Real.log (S.betaFamily β hβ hβ1 n).vertexCount)^S.gapExponent ≤ S.betaConstant β := by
  have hr := (S.betaFamily β hβ hβ1 n).routingFeasible_ceiling r hroute
  rw [betaFamily_ceiling,iterate_ceiling] at hr
  have hpow := S.iterate_log_power_bound hgap n
  have hnon := Real.rpow_nonneg (S.iterate n).log_vertexCount_nonneg S.gapExponent
  have hold : r*(Real.log (S.iterate n).vertexCount)^S.gapExponent ≤ 1 := by
    calc
      r*(Real.log (S.iterate n).vertexCount)^S.gapExponent ≤
          S.ceiling^(2^n)*(Real.log (S.iterate n).vertexCount)^S.gapExponent :=
        mul_le_mul_of_nonneg_right hr hnon
      _ ≤ S.ceiling^(2^n)*(1/S.ceiling)^(2^n) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg S.ceiling_pos.le _)
      _ = 1 := by rw [← mul_pow,one_div,mul_inv_cancel₀ (ne_of_gt S.ceiling_pos),one_pow]
  by_cases hr0 : 0 ≤ r
  · have hn : 2 ≤ (S.iterate n).vertexCount := by
      have hb := (S.iterate n).b_pos
      have hv := (S.iterate n).b_lt_vertexCount
      omega
    have hh := SubdivisionArithmetic.subdivision_polylog_bound hn
      (S.iterate n).two_m_le_three_vertices hβ hβ1 (S.gapExponent_pos hgap).le hr0 hold
    simpa only [betaFamily_vertexCount,betaConstant,betaLength] using hh
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg (S.betaFamily β hβ hβ1 n).log_vertexCount_nonneg S.gapExponent)).trans
        (S.betaConstant_pos hβ hβ1).le

end ScalarInstance

universe u v

/-- All graph properties in ScalarInstance refer to its actual physical graph.
The alphabet quantifiers are inside this fixed-family conclusion. -/
structure SimultaneousFamily (β : ℝ) (family : ℕ → ScalarInstance) (c K : ℝ) : Prop where
  exponent_pos : 0 < c
  prefactor_pos : 0 < K
  unbounded : ∀ N, N < (family N).vertexCount
  bipartite : ∀ n, ((family n).graph.deleted ∅).IsBipartite
  girth : ∀ n v (p : ((family n).graph.deleted ∅).Walk v v), p.IsCycle →
    ((family n).vertexCount:ℝ)^β ≤ p.length
  routing : ∀ n r, (family n).RoutingFeasible r → r*(Real.log (family n).vertexCount)^c ≤ K
  finite_protocols : ∀ n (r : ℝ), 0 ≤ r → r < 1 →
    ∃ B : ℕ, 0 < B ∧
      Nonempty (IntegralBlockProtocol (family n).graph (family n).k B (B+(family n).T)) ∧
      r < (B:ℝ)/(B+(family n).T)
  group_capacity : ∀ n (A : Type u) [AddCommGroup A] [Fintype A] [Nontrivial A],
    IsLUB (SymbolThroughput.symbolRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A) 1
  group_region : ∀ n (A : Type u) [AddCommGroup A] [Fintype A] [Nontrivial A],
    closure (VectorThroughput.vectorSymbolRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A) = VectorThroughput.unitCube
  field_capacity : ∀ n (F : Type v) [Field F] [Fintype F],
    IsLUB (SymbolThroughput.fieldLinearRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) 1
  field_region : ∀ n (F : Type v) [Field F] [Fintype F],
    closure (VectorThroughput.vectorFieldLinearRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) = VectorThroughput.unitCube

theorem betaFamily_properties (S : ScalarInstance) (hgap : S.ceiling < 1)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    SimultaneousFamily.{u,v} β (S.betaFamily β hβ hβ1) S.gapExponent (S.betaConstant β) where
  exponent_pos := S.gapExponent_pos hgap
  prefactor_pos := S.betaConstant_pos hβ hβ1
  unbounded := S.betaFamily_unbounded hgap hβ hβ1
  bipartite := S.betaFamily_bipartite hβ hβ1
  girth := fun n _ p hp => S.betaFamily_girth hβ hβ1 n p hp
  routing := S.betaFamily_routing hgap hβ hβ1
  finite_protocols := fun n r hr0 hr1 => (S.betaFamily β hβ hβ1 n).finite_rates_approach_one r hr0 hr1
  group_capacity := by intro n A _ _ _; exact (S.betaFamily β hβ hβ1 n).symbol_capacity_one
  group_region := by intro n A _ _ _; exact (S.betaFamily β hβ hβ1 n).symbol_region_cube
  field_capacity := by intro n F _ _; exact (S.betaFamily β hβ hβ1 n).field_linear_capacity_one
  field_region := by intro n F _ _; exact (S.betaFamily β hβ hβ1 n).field_linear_region_cube

/-- Unconditional final theorem. One positive exponent works for every beta;
for each beta the chosen graph family works simultaneously over all fields
and nontrivial finite abelian groups. No seed, cover or subdivision premise remains. -/
theorem simultaneous_polynomial_girth_families :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (family : ℕ → ScalarInstance) (K : ℝ), SimultaneousFamily.{u,v} β family c K := by
  obtain ⟨S,hgap⟩ := LiLi.Generalizations.Code.exists_scalar_counterexample_seed
  refine ⟨S.gapExponent,S.gapExponent_pos hgap,?_⟩
  intro β hβ hβ1
  exact ⟨S.betaFamily β hβ hβ1,S.betaConstant β,betaFamily_properties S hgap β hβ hβ1⟩

#print axioms betaFamily_properties
#print axioms simultaneous_polynomial_girth_families

end LiLi.Generalizations.BGS
