import Generalizations.BGS.FinalFamily
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Field-linear capacity over arbitrary fields

The alphabet need not be finite. Rates are dimensions per round. The upper
bound uses an injective linear map into the shared-edge round transcript.
-/

namespace LiLi.Further.ArbitraryFieldCapacity

open LiLi.InputFamily LiLi.Generalizations.Code LiLi.Generalizations.Audit

variable {V E I F : Type*} [Field F] {G : EdgeGraph V E}
  {source sink : I → V} {T : ℕ}

/-- Strict causality promotes actual local encoder linearity to payload linearity. -/
theorem payload_linear (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) :
    ∀ e, ∃ f : (I → F) →ₗ[F] F, ∀ x, C.payload e x = f x := by
  classical
  have main : ∀ n, ∀ e, (C.time e).val = n →
      ∃ f : (I → F) →ₗ[F] F, ∀ x, C.payload e x = f x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he
      obtain ⟨enc, henc⟩ := hC.1 e
      have past (p : CausalSymbolCode.LocalPast C e) :
          ∃ f : (I → F) →ₗ[F] F, ∀ x, C.payload p.val x = f x :=
        ih (C.time p.val).val (by have := p.property.2; omega) p.val rfl
      let src : (I → F) →ₗ[F] (CausalSymbolCode.LocalSource C e → F) :=
        LinearMap.pi fun i => LinearMap.proj i.val
      let recv : (I → F) →ₗ[F] (CausalSymbolCode.LocalPast C e → F) :=
        LinearMap.pi fun p => (past p).choose
      refine ⟨enc.comp (src.prod recv), ?_⟩
      intro x
      rw [C.payload_equation e x, henc]
      change enc ((fun i => x i.val), (fun p => C.payload p.val x)) = enc (src x, recv x)
      congr 1
      apply Prod.ext
      · rfl
      · funext p
        exact (past p).choose_spec x
  intro e
  exact main (C.time e).val e rfl

end LiLi.Further.ArbitraryFieldCapacity

namespace LiLi.Further.ArbitraryFieldCapacity

open LiLi.InputFamily LiLi.Generalizations.Code LiLi.Generalizations.Audit
open SymbolLeafCapacity

variable {V E I F : Type*} [Field F] {G : EdgeGraph V E}
  {source sink : I → V} {T B : ℕ}

noncomputable def inputForLinear (select : Fin B ↪ I) : (Fin B → F) →ₗ[F] (I → F) := by
  classical
  exact LinearMap.pi fun i => if h : ∃ b, select b = i then LinearMap.proj h.choose else 0

@[simp] theorem inputForLinear_apply (select : Fin B ↪ I) (X : Fin B → F) :
    inputForLinear select X = inputFor select X := by
  classical
  funext i
  simp only [inputForLinear, LinearMap.pi_apply, inputFor]
  split_ifs <;> rfl

noncomputable def packedTranscriptLinear (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) (cut : E) : (I → F) →ₗ[F] (Fin T → F) := by
  classical
  exact LinearMap.pi fun t => if h : ∃ e, C.edge e = cut ∧ C.time e = t
    then (payload_linear C hC h.choose).choose else 0

@[simp] theorem packedTranscriptLinear_apply (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) (cut : E) (x : I → F) :
    packedTranscriptLinear C hC cut x = packedTranscript C cut x := by
  classical
  funext t
  simp only [packedTranscriptLinear, LinearMap.pi_apply, packedTranscript]
  split_ifs with h
  · exact ((payload_linear C hC h.choose).choose_spec x).symm
  · rfl

/-- Dimension, rather than finite alphabet cardinality, bounds a linear leaf transcript. -/
theorem source_leaf_bound (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) (leaf : V) (cut : E)
    (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
    (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
    (away : ∀ b, sink (select b) ≠ leaf) : B ≤ T := by
  let L : (Fin B → F) →ₗ[F] (Fin T → F) :=
    (packedTranscriptLinear C hC cut).comp (inputForLinear select)
  have hL : Function.Injective L := by
    intro X Y hXY
    apply transcript_injective C leaf cut sole select at_leaf away
    simpa only [L, LinearMap.comp_apply, inputForLinear_apply, packedTranscriptLinear_apply]
      using hXY
  have h := LinearMap.finrank_le_finrank_of_injective hL
  simpa using h

#print axioms source_leaf_bound

end LiLi.Further.ArbitraryFieldCapacity

namespace LiLi.Further.ArbitraryFieldCapacity

open LiLi.InputFamily LiLi.Generalizations.Code LiLi.Generalizations.Audit
open SymbolThroughput VectorThroughput

variable {V E F : Type*} [Field F] (G : EdgeGraph V E) {K : ℕ}
  (source sink : Fin K → V)

/-- The common rate is bounded over every field, with arbitrary local coefficients. -/
theorem block_rate_le_one {B T : ℕ} (C : CausalSymbolCode G
    (fun i : Fin B × Fin K => source i.2)
    (fun i : Fin B × Fin K => sink i.2) T F)
    (hC : C.IsFieldLinear) (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = source j → e = cut)
    (away : sink j ≠ source j) : (B : ℝ) / T ≤ 1 := by
  let select : Fin B ↪ (Fin B × Fin K) :=
    ⟨fun b => (b,j), fun b c h => congrArg Prod.fst h⟩
  have h := source_leaf_bound C hC (source j) cut sole select
    (fun _ => rfl) (fun _ => away)
  by_cases hT : T = 0
  · simp [hT]
  · apply (div_le_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero hT)).mpr
    exact_mod_cast h

theorem fieldLinearRates_isLUB_one (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = source j → e = cut)
    (away : sink j ≠ source j) (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay) :
    IsLUB (fieldLinearRates G source sink F) 1 := by
  constructor
  · rintro r ⟨B,T,C,hC,rfl⟩
    exact block_rate_le_one G source sink C hC j cut sole away
  · intro u hu
    by_contra hn
    have hult : u < 1 := lt_of_not_ge hn
    obtain ⟨B,_,_,hB,⟨C⟩⟩ := finite_integral_pipeline_above G source sink delay codes u hult
    have hmem : (B : ℝ)/(B+delay) ∈ fieldLinearRates G source sink F := by
      refine ⟨B,B+delay,C.toSymbol,C.toSymbol_isFieldLinear,?_⟩
      simp
    exact (not_le_of_gt hB) (hu hmem)

/-- Every session coordinate is bounded by its own source leaf. -/
theorem vectorFieldLinearRates_subset_cube
    (cut : Fin K → E)
    (sole : ∀ i e b, G.endpoint e b = source i → e = cut i)
    (away : ∀ i, sink i ≠ source i) :
    vectorFieldLinearRates G source sink F ⊆ unitCube := by
  rintro r ⟨lengths,T,C,hC,hr⟩ i
  rw [hr i]
  constructor
  · positivity
  · let select : Fin (lengths i) ↪ (Σ j : Fin K, Fin (lengths j)) :=
      ⟨fun b => ⟨i,b⟩,fun a b h => eq_of_heq (Sigma.mk.inj h).2⟩
    have hb := source_leaf_bound C hC (source i) (cut i) (sole i)
      select (fun _ => rfl) (fun _ => away i)
    by_cases hT : T = 0
    · simp [hT]
    · apply (div_le_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero hT)).mpr
      exact_mod_cast hb

theorem closure_vectorFieldLinearRates_eq_cube
    (cut : Fin K → E)
    (sole : ∀ i e b, G.endpoint e b = source i → e = cut i)
    (away : ∀ i, sink i ≠ source i) (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay) :
    closure (vectorFieldLinearRates G source sink F) = unitCube := by
  apply Set.Subset.antisymm
  · exact closure_minimal
      (vectorFieldLinearRates_subset_cube G source sink cut sole away) unitCube_closed
  · intro r hr
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨B,lengths,_,_,⟨C⟩,happrox⟩ :=
      integral_vector_approximation G source sink delay codes r hr ε hε
    refine ⟨(fun i => (lengths i : ℝ)/(B+delay)),?_,?_⟩
    · exact ⟨lengths,B+delay,C.toSymbol,C.toSymbol_isFieldLinear,by intro i; simp⟩
    · apply (dist_pi_lt_iff hε).mpr
      intro i
      simpa [Real.dist_eq, abs_sub_comm] using happrox i

/-- An actual constructed scalar instance, with exactly its original terminal maps. -/
theorem scalar_field_linear_capacity_one (S : LiLi.Generalizations.BGS.ScalarInstance) :
    IsLUB (fieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) 1 := by
  let i : Fin S.k := ⟨0,S.k_pos⟩
  exact fieldLinearRates_isLUB_one S.graph _ _ i (S.sourceCut i)
    (S.sourceCut_sole i) (S.terminal_away i) S.T S.integralPipelineFamily

theorem scalar_field_linear_region_cube (S : LiLi.Generalizations.BGS.ScalarInstance) :
    closure (vectorFieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) = unitCube :=
  closure_vectorFieldLinearRates_eq_cube S.graph _ _
    S.sourceCut S.sourceCut_sole S.terminal_away S.T S.integralPipelineFamily

#print axioms fieldLinearRates_isLUB_one
#print axioms closure_vectorFieldLinearRates_eq_cube
#print axioms scalar_field_linear_capacity_one
#print axioms scalar_field_linear_region_cube

end LiLi.Further.ArbitraryFieldCapacity

namespace LiLi.Further.ArbitraryFieldCapacity

open LiLi.Generalizations.BGS LiLi.Generalizations.Audit

universe u v w

/-- The same unconditional family now works linearly over every field, finite or infinite.
The old finite-group conclusions, graph properties, and routing bounds are retained. -/
theorem arbitrary_field_polynomial_girth_families :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (family : ℕ → ScalarInstance) (K : ℝ),
        SimultaneousFamily.{u,v} β family c K ∧
        (∀ n (F : Type w) [Field F],
          IsLUB (SymbolThroughput.fieldLinearRates (family n).graph
            (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) 1) ∧
        (∀ n (F : Type w) [Field F],
          closure (VectorThroughput.vectorFieldLinearRates (family n).graph
            (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) =
              VectorThroughput.unitCube) := by
  obtain ⟨c,hc,hfam⟩ := simultaneous_polynomial_girth_families.{u,v}
  refine ⟨c,hc,?_⟩
  intro β hβ hβ1
  obtain ⟨family,K,hfamily⟩ := hfam β hβ hβ1
  refine ⟨family,K,hfamily,?_,?_⟩
  · intro n F _
    exact scalar_field_linear_capacity_one (F := F) (family n)
  · intro n F _
    exact scalar_field_linear_region_cube (F := F) (family n)

#print axioms arbitrary_field_polynomial_girth_families

end LiLi.Further.ArbitraryFieldCapacity
