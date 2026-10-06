import Further.PaperCoverage

/-!
Exact realization of every rational vector strictly below the coordinate-one
faces, with an explicit common duration and an alphabet-independent integer code.
-/

namespace LiLi.Generalizations.Further.ExactRationalVector

open LiLi.InputFamily LiLi.Generalizations.Code LiLi.Generalizations.Audit
open scoped BigOperators

/-- The rational points of the half-open unit cube, viewed in real rate space. -/
def rationalHalfOpenCube {K : ℕ} : Set (Fin K → ℝ) := {r |
  ∃ q : Fin K → ℚ, (∀ i, 0 ≤ q i ∧ q i < 1) ∧ ∀ i, r i = (q i : ℝ)}

/-- A finite rational vector has one positive denominator; all numerators stay
strictly below it. This representation is exact rather than an approximation. -/
theorem common_denominator {K : ℕ} (q : Fin K → ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1) :
    ∃ (d : ℕ) (a : Fin K → ℕ), 0 < d ∧ (∀ i, a i < d) ∧
      ∀ i, (a i : ℝ) / d = (q i : ℝ) := by
  classical
  let d : ℕ := ∏ i : Fin K, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hdiv (i : Fin K) : (q i).den ∣ d :=
    Finset.dvd_prod_of_mem (fun j : Fin K => (q j).den) (Finset.mem_univ i)
  let a : Fin K → ℕ := fun i => (q i).num.toNat * (d / (q i).den)
  have heq (i : Fin K) : (a i : ℝ) / d = (q i : ℝ) := by
    have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have hdenreal : ((q i).den : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (q i).den_pos
    have hnum : ((q i).num.toNat : ℝ) = ((q i).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq i).1)
    have hscale : (d / (q i).den : ℕ) * (q i).den = d := Nat.div_mul_cancel (hdiv i)
    have hscaleReal : ((d / (q i).den : ℕ) : ℝ) * (q i).den = d := by
      exact_mod_cast hscale
    rw [Rat.cast_def]
    apply (div_eq_div_iff hdreal hdenreal).2
    dsimp [a]
    push_cast
    rw [hnum]
    nlinarith
  refine ⟨d, a, hd, ?_, heq⟩
  intro i
  have hlt : (a i : ℝ) / d < 1 := by rw [heq]; exact_mod_cast (hq i).2
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  exact_mod_cast (div_lt_one hdreal).mp hlt

variable {V E : Type*} (G : EdgeGraph V E) {K : ℕ}
variable (source sink : Fin K → V)

/-- An exact finite integer realization. For denominator d and delay T, duration
is d(T+1), with message lengths a_i(T+1); the code is fixed before the alphabet. -/
theorem integral_exact_vector (delay : ℕ)
    (codes : SymbolThroughput.IntegralPipelineFamily G source sink delay)
    (d : ℕ) (hd : 0 < d) (a : Fin K → ℕ) (ha : ∀ i, a i < d) :
    ∃ lengths : Fin K → ℕ,
      (∀ i, lengths i = a i * (delay + 1)) ∧
      Nonempty (CausalIntegralCode G
        (fun p : Σ i : Fin K, Fin (lengths i) => source p.1)
        (fun p : Σ i : Fin K, Fin (lengths i) => sink p.1) (d * (delay + 1))) ∧
      ∀ i, (lengths i : ℝ) / (d * (delay + 1)) = (a i : ℝ) / d := by
  let D := d * (delay + 1)
  let B := D - delay
  have hD : delay < D := by dsimp [D]; nlinarith
  have hB : 0 < B := Nat.sub_pos_of_lt hD
  have hsum : B + delay = D := Nat.sub_add_cancel hD.le
  let lengths : Fin K → ℕ := fun i => a i * (delay + 1)
  have hle (i : Fin K) : lengths i ≤ B := by
    have hai := ha i
    have h : a i + 1 ≤ d := by omega
    have hmul := Nat.mul_le_mul_right (delay + 1) h
    apply (Nat.le_sub_iff_add_le hD.le).mpr
    dsimp [lengths, D]
    nlinarith [hmul]
  obtain ⟨C⟩ := codes B hB
  have hcode : Nonempty (CausalIntegralCode G
      (fun p : Σ i : Fin K, Fin (lengths i) => source p.1)
      (fun p : Σ i : Fin K, Fin (lengths i) => sink p.1) D) := by
    rw [← hsum]
    exact ⟨restrictBlockLengths lengths hle source sink C⟩
  refine ⟨lengths, fun _ => rfl, hcode, ?_⟩
  intro i
  have hL : ((delay : ℝ) + 1) ≠ 0 := by positivity
  simp only [lengths, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_mul_right _ _ hL

/-- Exact universal realization of every rational point in the half-open cube. -/
theorem integral_realization (delay : ℕ)
    (codes : SymbolThroughput.IntegralPipelineFamily G source sink delay)
    {r : Fin K → ℝ} (hr : r ∈ rationalHalfOpenCube) :
    ∃ lengths : Fin K → ℕ, ∃ D : ℕ, 0 < D ∧
      Nonempty (CausalIntegralCode G
        (fun p : Σ i : Fin K, Fin (lengths i) => source p.1)
        (fun p : Σ i : Fin K, Fin (lengths i) => sink p.1) D) ∧
      ∀ i, r i = (lengths i : ℝ) / D := by
  obtain ⟨q, hq, hrq⟩ := hr
  obtain ⟨d, a, hd, ha, heq⟩ := common_denominator q hq
  obtain ⟨lengths, _, hC, hrate⟩ := integral_exact_vector G source sink delay codes d hd a ha
  refine ⟨lengths, d * (delay + 1), Nat.mul_pos hd (by omega), hC, ?_⟩
  intro i
  push_cast
  rw [hrate, heq, hrq]

/-- The exact integer realization interpreted over any abelian group. -/
theorem rationalCube_subset_symbol {A : Type*} [AddCommGroup A]
    (delay : ℕ) (codes : SymbolThroughput.IntegralPipelineFamily G source sink delay) :
    rationalHalfOpenCube ⊆ VectorThroughput.vectorSymbolRates G source sink A := by
  intro r hr
  obtain ⟨lengths, D, _, ⟨C⟩, hrate⟩ := integral_realization G source sink delay codes hr
  exact ⟨lengths, D, C.toSymbol, hrate⟩

/-- The exact same integer realization is linear over any field, finite or infinite. -/
theorem rationalCube_subset_field {F : Type*} [Field F]
    (delay : ℕ) (codes : SymbolThroughput.IntegralPipelineFamily G source sink delay) :
    rationalHalfOpenCube ⊆ VectorThroughput.vectorFieldLinearRates G source sink F := by
  intro r hr
  obtain ⟨lengths, D, _, ⟨C⟩, hrate⟩ := integral_realization G source sink delay codes hr
  exact ⟨lengths, D, C.toSymbol, C.toSymbol_isFieldLinear, hrate⟩

#print axioms integral_realization
#print axioms rationalCube_subset_field

end LiLi.Generalizations.Further.ExactRationalVector
