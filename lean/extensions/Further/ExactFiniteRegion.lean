import Further.ExactRationalVector
import Further.StrictLeafCapacity

/-!
The exact finite-block region, not only its closure. The strict upper bound
excludes every coordinate-one boundary face; the integer lower construction
realizes every rational point of the half-open cube on the same terminal maps.
-/

namespace LiLi.Generalizations.Further

open LiLi.Generalizations.Code LiLi.Generalizations.BGS LiLi.Generalizations.Audit
open ExactRationalVector

/-- Every finite nonlinear symbol-code vector lies in the rational half-open cube. -/
theorem scalar_symbolRates_subset_rationalCube (S : BGS.ScalarInstance)
    {A : Type*} [Zero A] [Fintype A] [Nontrivial A] :
    VectorThroughput.vectorSymbolRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A ⊆ rationalHalfOpenCube := by
  intro r hr
  have hlt := LiLi.Further.StrictLeafCapacity.scalar_vectorSymbolRates_lt_one S hr
  obtain ⟨lengths, T, C, hrate⟩ := hr
  let q : Fin S.k → ℚ := fun i => (lengths i : ℚ) / T
  have heq (i : Fin S.k) : r i = (q i : ℝ) := by
    rw [hrate]
    simp [q]
  refine ⟨q, ?_, heq⟩
  intro i
  constructor
  · dsimp [q]
    positivity
  · have h : (q i : ℝ) < 1 := by rw [← heq]; exact hlt i
    exact_mod_cast h

/-- Exact finite symbol-code rate region for every nontrivial finite abelian group. -/
theorem scalar_symbol_region_exact (S : BGS.ScalarInstance)
    {A : Type*} [AddCommGroup A] [Fintype A] [Nontrivial A] :
    VectorThroughput.vectorSymbolRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A = rationalHalfOpenCube := by
  apply Set.Subset.antisymm
  · exact scalar_symbolRates_subset_rationalCube S
  · exact rationalCube_subset_symbol S.graph _ _ S.T S.integralPipelineFamily

/-- Every finite field-linear vector lies in the rational half-open cube,
including over infinite fields, with rates measured in field dimensions. -/
theorem scalar_fieldRates_subset_rationalCube (S : BGS.ScalarInstance)
    {F : Type*} [Field F] :
    VectorThroughput.vectorFieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F ⊆ rationalHalfOpenCube := by
  intro r hr
  have hlt := LiLi.Further.StrictLeafCapacity.scalar_vectorFieldLinearRates_lt_one S hr
  obtain ⟨lengths, T, C, hC, hrate⟩ := hr
  let q : Fin S.k → ℚ := fun i => (lengths i : ℚ) / T
  have heq (i : Fin S.k) : r i = (q i : ℝ) := by
    rw [hrate]
    simp [q]
  refine ⟨q, ?_, heq⟩
  intro i
  constructor
  · dsimp [q]
    positivity
  · have h : (q i : ℝ) < 1 := by rw [← heq]; exact hlt i
    exact_mod_cast h

/-- Exact finite field-linear rate region over every field, finite or infinite. -/
theorem scalar_field_region_exact (S : BGS.ScalarInstance)
    {F : Type*} [Field F] :
    VectorThroughput.vectorFieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F = rationalHalfOpenCube := by
  apply Set.Subset.antisymm
  · exact scalar_fieldRates_subset_rationalCube S
  · exact rationalCube_subset_field S.graph _ _ S.T S.integralPipelineFamily

universe u v w

/-- A paper-shaped family with exact finite regions and arbitrary-field capacity.
This extends the paper wrapper; no graph, routing, terminal, or alphabet-uniformity
conclusion is dropped. -/
structure ExactSimultaneousFamily (β : ℝ) (family : ℕ → BGS.ScalarInstance)
    (c K ρ : ℝ) : Prop extends PaperSimultaneousFamily.{u,v} β family c K ρ where
  symbol_region_exact : ∀ n (A : Type u) [AddCommGroup A] [Fintype A] [Nontrivial A],
    VectorThroughput.vectorSymbolRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A = rationalHalfOpenCube
  field_region_exact : ∀ n (F : Type w) [Field F],
    VectorThroughput.vectorFieldLinearRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F = rationalHalfOpenCube
  arbitrary_field_capacity : ∀ n (F : Type w) [Field F],
    IsLUB (SymbolThroughput.fieldLinearRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) 1
  arbitrary_field_closure : ∀ n (F : Type w) [Field F],
    closure (VectorThroughput.vectorFieldLinearRates (family n).graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) = VectorThroughput.unitCube

/-- Exact finite regions and arbitrary-field linear capacity on the very same
unconditional simultaneous polynomial-girth families. -/
theorem exact_polynomial_girth_families :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        ∃ (family : ℕ → BGS.ScalarInstance) (K : ℝ),
          ExactSimultaneousFamily.{u,v,w} β family c K ρ := by
  obtain ⟨c, ρ, hc, hρ, hρ1, hf⟩ := simultaneous_polynomial_girth_families_paper.{u,v}
  refine ⟨c, ρ, hc, hρ, hρ1, ?_⟩
  intro β hβ hβ1
  obtain ⟨family, K, hfamily⟩ := hf β hβ hβ1
  refine ⟨family, K, {
    toPaperSimultaneousFamily := hfamily
    symbol_region_exact := ?_
    field_region_exact := ?_
    arbitrary_field_capacity := ?_
    arbitrary_field_closure := ?_ }⟩
  · intro n A _ _ _
    exact scalar_symbol_region_exact (family n)
  · intro n F _
    exact scalar_field_region_exact (family n)
  · intro n F _
    exact LiLi.Further.ArbitraryFieldCapacity.scalar_field_linear_capacity_one (family n)
  · intro n F _
    exact LiLi.Further.ArbitraryFieldCapacity.scalar_field_linear_region_cube (family n)

#print axioms scalar_symbol_region_exact
#print axioms scalar_field_region_exact
#print axioms exact_polynomial_girth_families

end LiLi.Generalizations.Further
