import Generalizations.Audit.SymbolThroughput
import Generalizations.Code.IntegralInputRestriction
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Heterogeneous finite message rates and the coding-region closure

The input domain is the dependent sum of the individual message coordinates.
The lower construction uses actual zero-padded/restricted integer codes; the
upper bound applies to all deterministic local symbol functions. Every result
is conditional on the supplied actual common integer pipeline family.
-/

namespace LiLi.Generalizations.Audit.VectorThroughput

open LiLi.InputFamily LiLi.Generalizations.Code
open SymbolThroughput

variable {V E : Type*} (G : EdgeGraph V E) {K : ℕ}
variable (source sink : Fin K → V)

def vectorSymbolRates (A : Type*) : Set (Fin K → ℝ) := {r |
  ∃ lengths : Fin K → ℕ, ∃ T : ℕ,
  ∃ _C : CausalSymbolCode G
    (fun p : Σ i : Fin K, Fin (lengths i) => source p.1)
    (fun p : Σ i : Fin K, Fin (lengths i) => sink p.1) T A,
    ∀ i, r i = (lengths i : ℝ)/T}

def vectorFieldLinearRates (F : Type*) [Field F] : Set (Fin K → ℝ) := {r |
  ∃ lengths : Fin K → ℕ, ∃ T : ℕ,
  ∃ C : CausalSymbolCode G
    (fun p : Σ i : Fin K, Fin (lengths i) => source p.1)
    (fun p : Σ i : Fin K, Fin (lengths i) => sink p.1) T F,
    C.IsFieldLinear ∧ ∀ i, r i = (lengths i : ℝ)/T}

def unitCube : Set (Fin K → ℝ) := {r | ∀ i, 0 ≤ r i ∧ r i ≤ 1}

theorem unitCube_closed : IsClosed (unitCube (K := K)) := by
  have h : unitCube (K := K) =
      ⋂ i : Fin K, (fun r : Fin K → ℝ => r i) ⁻¹' Set.Icc 0 1 := by
    ext r
    simp [unitCube]
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

theorem field_subset_symbol (F : Type*) [Field F] :
    vectorFieldLinearRates G source sink F ⊆ vectorSymbolRates G source sink F := by
  rintro r ⟨lengths,T,C,_,hr⟩
  exact ⟨lengths,T,C,hr⟩

/-- An actual finite integer code approximates all coordinates at once.
The selected message lengths, schedule and integer data do not depend on an alphabet. -/
theorem integral_vector_approximation (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay)
    (r : Fin K → ℝ) (hr : r ∈ unitCube) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∃ lengths : Fin K → ℕ,
      0 < B ∧ (∀ i, lengths i ≤ B) ∧
      Nonempty (CausalIntegralCode G
        (fun p : Σ i : Fin K, Fin (lengths i) => source p.1)
        (fun p : Σ i : Fin K, Fin (lengths i) => sink p.1) (B+delay)) ∧
      ∀ i, |(lengths i : ℝ)/(B+delay) - r i| < ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max (0 : ℝ) (((delay : ℝ)+1)/ε))
  have hBreal : (0 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hBpos : 0 < B := by exact_mod_cast hBreal
  have hden : (0 : ℝ) < (B : ℝ)+delay := by positivity
  have hdiv : ((delay : ℝ)+1)/ε < B := (le_max_right _ _).trans_lt hB
  have hbudget : (delay : ℝ)+1 < ε*((B : ℝ)+delay) := by
    have h := (div_lt_iff₀ hε).mp hdiv
    have hd := mul_nonneg hε.le (Nat.cast_nonneg delay : (0 : ℝ) ≤ delay)
    nlinarith
  let lengths : Fin K → ℕ := fun i => ⌊r i * (B : ℝ)⌋₊
  have hfloor (i : Fin K) : (lengths i : ℝ) ≤ r i * B :=
    Nat.floor_le (mul_nonneg (hr i).1 hBreal.le)
  have hfloor' (i : Fin K) : r i * B < (lengths i : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hlengths (i : Fin K) : lengths i ≤ B := by
    have h : (lengths i : ℝ) ≤ B :=
      (hfloor i).trans (by simpa using mul_le_mul_of_nonneg_right (hr i).2 hBreal.le)
    exact_mod_cast h
  obtain ⟨C⟩ := codes B hBpos
  refine ⟨B,lengths,hBpos,hlengths,⟨restrictBlockLengths lengths hlengths source sink C⟩,?_⟩
  intro i
  have hd : r i * (delay : ℝ) ≤ delay := by
    simpa using mul_le_mul_of_nonneg_right (hr i).2 (Nat.cast_nonneg delay : (0 : ℝ) ≤ delay)
  have hd0 : 0 ≤ r i * (delay : ℝ) :=
    mul_nonneg (hr i).1 (Nat.cast_nonneg delay)
  have hrate : (lengths i : ℝ)/((B : ℝ)+delay) ≤ r i := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [hfloor i]
  have hnum : r i*((B : ℝ)+delay) - (lengths i : ℝ) < (delay : ℝ)+1 := by
    nlinarith [hfloor' i]
  have herr : r i - (lengths i : ℝ)/((B : ℝ)+delay) <
      ((delay : ℝ)+1)/((B : ℝ)+delay) := by
    apply (lt_div_iff₀ hden).mpr
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    exact hnum
  have hfinal : ((delay : ℝ)+1)/((B : ℝ)+delay) < ε :=
    (div_lt_iff₀ hden).mpr hbudget
  rw [abs_of_nonpos (sub_nonpos.mpr hrate)]
  simpa only [neg_sub] using herr.trans hfinal

section UpperBound

variable {A : Type*} [Zero A] [Fintype A] [Nontrivial A]

theorem vectorSymbolRates_subset_cube
    (cut : Fin K → E)
    (sole : ∀ i e b, G.endpoint e b = source i → e = cut i)
    (away : ∀ i, sink i ≠ source i) :
    vectorSymbolRates G source sink A ⊆ unitCube := by
  rintro r ⟨lengths,T,C,hr⟩ i
  rw [hr i]
  constructor
  · positivity
  · let select : Fin (lengths i) ↪ (Σ j : Fin K, Fin (lengths j)) :=
      ⟨fun b => ⟨i,b⟩,fun a b h => eq_of_heq (Sigma.mk.inj h).2⟩
    have hb := SymbolLeafCapacity.source_leaf_bound C (source i) (cut i) (sole i)
      select (fun _ => rfl) (fun _ => away i)
    by_cases hT : T = 0
    · simp [hT]
    · apply (div_le_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero hT)).mpr
      exact_mod_cast hb

end UpperBound

section Closure

variable {A : Type*} [AddCommGroup A] [Fintype A] [Nontrivial A]

theorem closure_vectorSymbolRates_eq_cube
    (cut : Fin K → E)
    (sole : ∀ i e b, G.endpoint e b = source i → e = cut i)
    (away : ∀ i, sink i ≠ source i) (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay) :
    closure (vectorSymbolRates G source sink A) = unitCube := by
  apply Set.Subset.antisymm
  · exact closure_minimal
      (vectorSymbolRates_subset_cube G source sink cut sole away) unitCube_closed
  · intro r hr
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨B,lengths,_,_,⟨C⟩,happrox⟩ :=
      integral_vector_approximation G source sink delay codes r hr ε hε
    refine ⟨(fun i => (lengths i : ℝ)/(B+delay)),?_,?_⟩
    · exact ⟨lengths,B+delay,C.toSymbol,by intro i; simp⟩
    · apply (dist_pi_lt_iff hε).mpr
      intro i
      simpa [Real.dist_eq, abs_sub_comm] using happrox i

variable {F : Type*} [Field F] [Fintype F]

theorem closure_vectorFieldLinearRates_eq_cube
    (cut : Fin K → E)
    (sole : ∀ i e b, G.endpoint e b = source i → e = cut i)
    (away : ∀ i, sink i ≠ source i) (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay) :
    closure (vectorFieldLinearRates G source sink F) = unitCube := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ unitCube_closed
    exact (field_subset_symbol G source sink F).trans
      (vectorSymbolRates_subset_cube G source sink cut sole away)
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

end Closure

#print axioms integral_vector_approximation
#print axioms vectorSymbolRates_subset_cube
#print axioms closure_vectorSymbolRates_eq_cube
#print axioms closure_vectorFieldLinearRates_eq_cube

end LiLi.Generalizations.Audit.VectorThroughput

