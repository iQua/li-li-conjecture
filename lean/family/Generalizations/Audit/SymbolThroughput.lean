import Generalizations.Audit.SymbolLeafCapacity
import Generalizations.Audit.SymbolFieldLinearityRegression
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Actual finite symbol and field-linear rate sets

These are conditional closure lemmas for a supplied actual integer pipeline
family. The graph and integer codes are supplied before the alphabet is chosen.
They do not construct the universal input family or the split/tensor pipeline.
-/

namespace LiLi.Generalizations.Audit.SymbolThroughput

open LiLi.InputFamily LiLi.Generalizations.Code

variable {V E : Type*} (G : EdgeGraph V E) {K : ℕ}
variable (source sink : Fin K → V)

/-- Rates of actual deterministic fixed-schedule finite-alphabet protocols. -/
def symbolRates (A : Type*) : Set ℝ := {r | ∃ B T : ℕ,
  ∃ _C : CausalSymbolCode G
    (fun i : Fin B × Fin K => source i.2)
    (fun i : Fin B × Fin K => sink i.2) T A,
    r = (B : ℝ) / T}

/-- The local encoder and decoder maps may use arbitrary field coefficients. -/
def fieldLinearRates (F : Type*) [Field F] : Set ℝ := {r | ∃ B T : ℕ,
  ∃ C : CausalSymbolCode G
    (fun i : Fin B × Fin K => source i.2)
    (fun i : Fin B × Fin K => sink i.2) T F,
    C.IsFieldLinear ∧ r = (B : ℝ) / T}

theorem fieldLinearRates_subset_symbolRates (F : Type*) [Field F] :
    fieldLinearRates G source sink F ⊆ symbolRates G source sink F := by
  rintro r ⟨B,T,C,_,hr⟩
  exact ⟨B,T,C,hr⟩

/-- One family of integer code data, with no alphabet parameter. -/
def IntegralPipelineFamily (delay : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B →
    Nonempty (CausalIntegralCode G
      (fun i : Fin B × Fin K => source i.2)
      (fun i : Fin B × Fin K => sink i.2) (B+delay))

/-- Elementary cofinality is reproved here to avoid importing the original
ThroughputOne module's full Mathlib umbrella into every new rate theorem. -/
theorem finite_rates_cofinal (delay : ℕ) {u : ℝ} (hu : u < 1) :
    ∃ B : ℕ, u < (B : ℝ) / (B + delay) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max (0 : ℝ) (u * delay / (1-u)))
  have hbpos : (0 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hdiv : u * delay / (1-u) < (B : ℝ) := (le_max_right _ _).trans_lt hB
  have hh : u * delay < (B : ℝ) * (1-u) :=
    (div_lt_iff₀ (by linarith)).mp hdiv
  refine ⟨B, (lt_div_iff₀
    (show (0 : ℝ) < (B : ℝ) + delay by positivity)).mpr ?_⟩
  nlinarith

/-- This returns an actual positive finite code, not a limiting protocol.
The chosen integer data subsequently works for all abelian alphabets. -/
theorem finite_integral_pipeline_above (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay)
    (u : ℝ) (hu : u < 1) :
    ∃ B : ℕ, 0 < B ∧ 0 < B+delay ∧
      u < (B : ℝ)/(B+delay) ∧
      Nonempty (CausalIntegralCode G
        (fun i : Fin B × Fin K => source i.2)
        (fun i : Fin B × Fin K => sink i.2) (B+delay)) := by
  have hmax : max u 0 < (1 : ℝ) := max_lt hu (by norm_num)
  obtain ⟨B,hB⟩ := finite_rates_cofinal delay hmax
  have hpositive : (0 : ℝ) < (B : ℝ)/(B+delay) :=
    (le_max_right u 0).trans_lt hB
  have hBne : B ≠ 0 := by
    intro hzero
    simp [hzero] at hpositive
  have hBpos := Nat.pos_of_ne_zero hBne
  exact ⟨B,hBpos,by omega,(le_max_left u 0).trans_lt hB,codes B hBpos⟩

variable {A : Type*} [AddCommGroup A] [Fintype A] [Nontrivial A]

/-- Upper bound for all deterministic local symbol functions, including
nonlinear ones; the lower bound uses the supplied universal integer pipeline. -/
theorem symbolRates_isLUB_one (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = source j → e = cut)
    (away : sink j ≠ source j) (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay) :
    IsLUB (symbolRates G source sink A) 1 := by
  constructor
  · rintro r ⟨B,T,C,rfl⟩
    exact SymbolLeafCapacity.block_rate_le_one source sink C j cut sole away
  · intro u hu
    by_contra hn
    have hult : u < 1 := lt_of_not_ge hn
    obtain ⟨B,_,_,hB,⟨C⟩⟩ := finite_integral_pipeline_above G source sink delay codes u hult
    have hmem : (B : ℝ)/(B+delay) ∈ symbolRates G source sink A := by
      refine ⟨B,B+delay,C.toSymbol,?_⟩
      simp
    exact (not_le_of_gt hB) (hu hmem)

variable {F : Type*} [Field F] [Fintype F]

/-- Field-linearity refers to the actual local functions of the finite codes,
and the upper bound allows arbitrary coefficients in F. -/
theorem fieldLinearRates_isLUB_one (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = source j → e = cut)
    (away : sink j ≠ source j) (delay : ℕ)
    (codes : IntegralPipelineFamily G source sink delay) :
    IsLUB (fieldLinearRates G source sink F) 1 := by
  constructor
  · intro r hr
    exact (symbolRates_isLUB_one (A := F) G source sink j cut sole away delay codes).1
      (fieldLinearRates_subset_symbolRates G source sink F hr)
  · intro u hu
    by_contra hn
    have hult : u < 1 := lt_of_not_ge hn
    obtain ⟨B,_,_,hB,⟨C⟩⟩ := finite_integral_pipeline_above G source sink delay codes u hult
    have hmem : (B : ℝ)/(B+delay) ∈ fieldLinearRates G source sink F := by
      refine ⟨B,B+delay,C.toSymbol,C.toSymbol_isFieldLinear,?_⟩
      simp
    exact (not_le_of_gt hB) (hu hmem)

#print axioms finite_integral_pipeline_above
#print axioms symbolRates_isLUB_one
#print axioms fieldLinearRates_isLUB_one

end LiLi.Generalizations.Audit.SymbolThroughput

