import Further.PaperCoverage
import Further.ExactFiniteRegion

/-!
# Near-linear physical girth while retaining a polylogarithmic coding gap

An exponential-in-log-squared even subdivision of each tensor core produces one
family with girth n / (2 exp(sqrt(log n))) and a positive polylog gap exponent.
-/

namespace LiLi.Further.NearLinearGirth

open LiLi.Generalizations.BGS

noncomputable def length (n : ℕ) : ℕ :=
  2 * Nat.ceil (Real.exp ((Real.log n)^2))

theorem length_even (n : ℕ) : Even (length n) :=
  ⟨Nat.ceil (Real.exp ((Real.log n)^2)), by unfold length; omega⟩

theorem length_bounds (n : ℕ) :
    2 ≤ length n ∧ Real.exp ((Real.log n)^2) ≤ length n ∧
      (length n : ℝ) ≤ 4 * Real.exp ((Real.log n)^2) := by
  let x := Real.exp ((Real.log n)^2)
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hc := Nat.le_ceil x
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have hp : 1 ≤ Nat.ceil x := by exact_mod_cast (hx.trans hc)
  have hlen : (length n : ℝ) = 2*(Nat.ceil x : ℝ) := by
    simp only [length,Nat.cast_mul,Nat.cast_ofNat,x]
  refine ⟨by change 2 ≤ 2*Nat.ceil x; omega,?_,?_⟩
  · rw [hlen]
    change x ≤ 2*(Nat.ceil x : ℝ)
    nlinarith
  · rw [hlen]
    change 2*(Nat.ceil x : ℝ) ≤ 4*x
    linarith

theorem half_le_log {n : ℕ} (hn : 2 ≤ n) : (1/2:ℝ) ≤ Real.log n := by
  have htwo : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact htwo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

theorem subdivisionSize_ge_length {n m L : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hL : 1 ≤ L) : L ≤ SubdivisionArithmetic.subdivisionSize n m L := by
  have h := Nat.mul_le_mul_left (L-1) hm
  dsimp [SubdivisionArithmetic.subdivisionSize]
  omega

/-- The final physical size has logarithm at most nine times the core log squared. -/
theorem log_size_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2*m ≤ 3*n) :
    Real.log (SubdivisionArithmetic.subdivisionSize n m (length n)) ≤
      9*(Real.log n)^2 := by
  obtain ⟨hL,_,hLu⟩ := length_bounds n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : (0:ℝ) < SubdivisionArithmetic.subdivisionSize n m (length n) := by
    have : 0 < SubdivisionArithmetic.subdivisionSize n m (length n) := by
      dsimp [SubdivisionArithmetic.subdivisionSize]; omega
    exact_mod_cast this
  have hsz : (SubdivisionArithmetic.subdivisionSize n m (length n) : ℝ) ≤
      2*(n:ℝ)*(length n) := by
    exact_mod_cast SubdivisionArithmetic.subdivisionSize_le_two_nL (by omega : 1 ≤ length n) hm
  have hsz' : (SubdivisionArithmetic.subdivisionSize n m (length n) : ℝ) ≤
      8*(n:ℝ)*Real.exp ((Real.log n)^2) := by
    have h := mul_le_mul_of_nonneg_left hLu (by positivity : (0:ℝ) ≤ 2*(n:ℝ))
    nlinarith
  have hlog := Real.log_le_log hs0 hsz'
  rw [Real.log_mul (by positivity : (8:ℝ)*(n:ℝ) ≠ 0) (Real.exp_ne_zero _),
    Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hn0.ne',Real.log_exp] at hlog
  have hlog8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have ht := half_le_log hn
  have htwo : Real.log 2 ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn)
  rw [hlog8] at hlog
  nlinarith

/-- Converting the core count into a subpolynomial deficit in final physical size. -/
theorem core_size_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (n:ℝ) ≤ Real.exp (Real.sqrt (Real.log
      (SubdivisionArithmetic.subdivisionSize n m (length n)))) := by
  obtain ⟨hL,hLl,_⟩ := length_bounds n
  have hs := subdivisionSize_ge_length (by omega : 1 ≤ n) hm (by omega : 1 ≤ length n)
  have hsreal : (length n : ℝ) ≤ SubdivisionArithmetic.subdivisionSize n m (length n) := by
    exact_mod_cast hs
  have hlog := Real.log_le_log (Real.exp_pos _) (hLl.trans hsreal)
  rw [Real.log_exp] at hlog
  have hnon : 0 ≤ Real.log (SubdivisionArithmetic.subdivisionSize n m (length n)) :=
    (sq_nonneg _).trans hlog
  have hsqrt := Real.sq_sqrt hnon
  have hsqrt0 := Real.sqrt_nonneg (Real.log (SubdivisionArithmetic.subdivisionSize n m (length n)))
  have ht := half_le_log hn
  have h : Real.log n ≤ Real.sqrt (Real.log
      (SubdivisionArithmetic.subdivisionSize n m (length n))) := by nlinarith
  have hh := Real.exp_le_exp.mpr h
  rwa [Real.exp_log (by exact_mod_cast (show 0 < n by omega))] at hh

/-- Every inherited cycle lower bound L exceeds the advertised near-linear target. -/
theorem near_linear_le_length {n m : ℕ} (hn : 2 ≤ n) (hm0 : 1 ≤ m)
    (hm : 2*m ≤ 3*n) :
    (SubdivisionArithmetic.subdivisionSize n m (length n) : ℝ) /
      (2*Real.exp (Real.sqrt (Real.log
        (SubdivisionArithmetic.subdivisionSize n m (length n))))) ≤ length n := by
  have hL := (length_bounds n).1
  have hsz : (SubdivisionArithmetic.subdivisionSize n m (length n) : ℝ) ≤
      2*(n:ℝ)*(length n) := by
    exact_mod_cast SubdivisionArithmetic.subdivisionSize_le_two_nL (by omega : 1 ≤ length n) hm
  have hcore := core_size_bound hn hm0
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hcore (by positivity : (0:ℝ) ≤ 2*(length n : ℝ))
  nlinarith

#print axioms log_size_bound
#print axioms near_linear_le_length

end LiLi.Further.NearLinearGirth

namespace LiLi.Further.NearLinearGirth

open LiLi.Generalizations.BGS LiLi.Generalizations.Code LiLi.Generalizations.Audit

/-- The actual tensor iterate, followed by one specified even uniform subdivision. -/
noncomputable def family (S : ScalarInstance) (j : ℕ) : ScalarInstance :=
  (S.iterate j).uniformSubdivision (length (S.iterate j).vertexCount)
    (length_bounds _).1

@[simp] theorem family_vertexCount (S : ScalarInstance) (j : ℕ) :
    (family S j).vertexCount = SubdivisionArithmetic.subdivisionSize
      (S.iterate j).vertexCount (S.iterate j).m (length (S.iterate j).vertexCount) :=
  (S.iterate j).uniformSubdivision_vertexCount _ _

@[simp] theorem family_ceiling (S : ScalarInstance) (j : ℕ) :
    (family S j).ceiling = S.ceiling^(2^j) := by
  rw [family,ScalarInstance.uniformSubdivision_ceiling,ScalarInstance.iterate_ceiling]

theorem family_unbounded (S : ScalarInstance) (hgap : S.ceiling < 1) (j : ℕ) :
    j < (family S j).vertexCount := by
  have h := S.iterate_vertexCount_unbounded hgap j
  rw [family_vertexCount]
  dsimp [SubdivisionArithmetic.subdivisionSize]
  omega

theorem family_bipartite (S : ScalarInstance) (j : ℕ) :
    ((family S j).graph.deleted ∅).IsBipartite :=
  (S.iterate j).uniformSubdivision_bipartite _ _ (length_even _)

theorem family_girth (S : ScalarInstance) (j : ℕ)
    {v} (p : ((family S j).graph.deleted ∅).Walk v v) (hp : p.IsCycle) :
    ((family S j).vertexCount : ℝ) /
      (2*Real.exp (Real.sqrt (Real.log (family S j).vertexCount))) ≤ p.length := by
  have hn : 2 ≤ (S.iterate j).vertexCount := by
    have hb := (S.iterate j).b_pos
    have hv := (S.iterate j).b_lt_vertexCount
    omega
  have h := near_linear_le_length hn (S.iterate j).m_pos (S.iterate j).two_m_le_three_vertices
  have hg := (S.iterate j).uniformSubdivision_girth
    (length (S.iterate j).vertexCount) (length_bounds _).1 p hp
  rw [family_vertexCount]
  exact h.trans (by exact_mod_cast hg)

/-- Numeric routing certificate after subdivision; ordinary real routing is unchanged. -/
theorem family_core_routing (S : ScalarInstance) (hgap : S.ceiling < 1)
    (j : ℕ) (r : ℝ) (hr : (family S j).RoutingFeasible r) :
    r*(Real.log (S.iterate j).vertexCount)^S.gapExponent ≤ 1 := by
  have hroute := (family S j).routingFeasible_ceiling r hr
  rw [family_ceiling] at hroute
  have hpow := S.iterate_log_power_bound hgap j
  have hnon := Real.rpow_nonneg (S.iterate j).log_vertexCount_nonneg S.gapExponent
  calc
    r*(Real.log (S.iterate j).vertexCount)^S.gapExponent ≤
        S.ceiling^(2^j)*(Real.log (S.iterate j).vertexCount)^S.gapExponent :=
      mul_le_mul_of_nonneg_right hroute hnon
    _ ≤ S.ceiling^(2^j)*(1/S.ceiling)^(2^j) :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg S.ceiling_pos.le _)
    _ = 1 := by rw [← mul_pow,one_div,mul_inv_cancel₀ (ne_of_gt S.ceiling_pos),one_pow]

theorem family_routing (S : ScalarInstance) (hgap : S.ceiling < 1)
    (j : ℕ) (r : ℝ) (hr : (family S j).RoutingFeasible r) :
    r*(Real.log (family S j).vertexCount)^(S.gapExponent/2) ≤
      (9:ℝ)^(S.gapExponent/2) := by
  have hc := S.gapExponent_pos hgap
  by_cases hr0 : 0 ≤ r
  · have hn : 2 ≤ (S.iterate j).vertexCount := by
      have hb := (S.iterate j).b_pos
      have hv := (S.iterate j).b_lt_vertexCount
      omega
    have hlog := log_size_bound hn (S.iterate j).two_m_le_three_vertices
    rw [← family_vertexCount] at hlog
    have hpow := Real.rpow_le_rpow (family S j).log_vertexCount_nonneg hlog
      (show 0 ≤ S.gapExponent/2 by positivity)
    have hsq : ((Real.log (S.iterate j).vertexCount)^2)^(S.gapExponent/2) =
        (Real.log (S.iterate j).vertexCount)^S.gapExponent := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (S.iterate j).log_vertexCount_nonneg]
      congr 1
      ring
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) (sq_nonneg _),hsq] at hpow
    have hbase := family_core_routing S hgap j r hr
    calc
      r*(Real.log (family S j).vertexCount)^(S.gapExponent/2) ≤
          r*((9:ℝ)^(S.gapExponent/2)*(Real.log (S.iterate j).vertexCount)^S.gapExponent) :=
        mul_le_mul_of_nonneg_left hpow hr0
      _ = (9:ℝ)^(S.gapExponent/2)*(r*(Real.log (S.iterate j).vertexCount)^S.gapExponent) := by ring
      _ ≤ (9:ℝ)^(S.gapExponent/2)*1 :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg (by norm_num) _)
      _ = (9:ℝ)^(S.gapExponent/2) := by ring
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg (family S j).log_vertexCount_nonneg _)).trans
        (Real.rpow_nonneg (by norm_num) _)

#print axioms family_girth
#print axioms family_routing

end LiLi.Further.NearLinearGirth

namespace LiLi.Further.NearLinearGirth

open LiLi.Generalizations.BGS

noncomputable def betaThreshold (β : ℝ) : ℝ :=
  (2/(1-β))^2 + 2*Real.log 2/(1-β) + 1

/-- The advertised girth lower bound eventually dominates every fixed sublinear power. -/
theorem power_le_near_linear {x β : ℝ} (hx : 1 ≤ x) (hβ : β < 1)
    (hlarge : betaThreshold β ≤ Real.log x) :
    x^β ≤ x/(2*Real.exp (Real.sqrt (Real.log x))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hd : 0 < 1-β := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have ha : (2/(1-β))^2 ≤ Real.log x := by
    have hb0 : 0 ≤ 2*Real.log 2/(1-β) := by positivity
    dsimp [betaThreshold] at hlarge
    linarith
  have hb : 2*Real.log 2/(1-β) ≤ Real.log x := by
    dsimp [betaThreshold] at hlarge
    nlinarith [sq_nonneg (2/(1-β))]
  have hA := mul_le_mul_of_nonneg_left ha (sq_nonneg (1-β))
  have hcancel : (1-β)^2 * (2/(1-β))^2 = 4 := by
    field_simp
    <;> ring
  rw [hcancel] at hA
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg (Real.log x)
  have hds0 := mul_nonneg hd.le hs0
  have hds : 2 ≤ (1-β)*Real.sqrt (Real.log x) := by
    rw [← hs] at hA
    nlinarith
  have htime := mul_le_mul_of_nonneg_right hds hs0
  have hB := (div_le_iff₀ hd).mp hb
  have hsum : Real.log 2 + Real.sqrt (Real.log x) ≤ (1-β)*Real.log x := by
    nlinarith [hs]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 β) (div_pos hx0 (by positivity))).mp
  rw [Real.log_rpow hx0, Real.log_div hx0.ne' (by positivity),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _),Real.log_exp]
  nlinarith

/-- One family works eventually for all fixed beta, with no family reselection. -/
theorem family_eventual_power_girth (S : ScalarInstance) (hgap : S.ceiling < 1)
    (β : ℝ) (hβ : β < 1) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∀ v (p : ((family S j).graph.deleted ∅).Walk v v),
      p.IsCycle → ((family S j).vertexCount:ℝ)^β ≤ p.length := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (Real.exp (betaThreshold β))
  refine ⟨J,?_⟩
  intro j hj v p hp
  have hsize : (j:ℝ) < (family S j).vertexCount := by
    exact_mod_cast family_unbounded S hgap j
  have hexp : Real.exp (betaThreshold β) < (family S j).vertexCount :=
    (hJ.trans_le (by exact_mod_cast hj)).trans hsize
  have hlarge := Real.log_le_log (Real.exp_pos _) hexp.le
  rw [Real.log_exp] at hlarge
  have hn : (1:ℝ) ≤ (family S j).vertexCount := by
    exact_mod_cast (family S j).vertexCount_pos
  exact (power_le_near_linear hn hβ hlarge).trans (family_girth S j p hp)

#print axioms family_eventual_power_girth

end LiLi.Further.NearLinearGirth

namespace LiLi.Further.NearLinearGirth

open LiLi.Generalizations.BGS LiLi.Generalizations.Code LiLi.Generalizations.Audit
open LiLi.Generalizations.Further

universe u v w

/-- All previously established coding and routing properties are retained. The
inherited exponent-zero girth field only packages the common invariants; the
actual stronger physical girth bound is explicit below. -/
structure NearLinearFamily (graphs : ℕ → LiLi.Generalizations.BGS.ScalarInstance)
    (c K ρ : ℝ) : Prop extends ExactSimultaneousFamily.{u,v,w} 0 graphs c K ρ where
  near_linear_girth : ∀ j v (p : ((graphs j).graph.deleted ∅).Walk v v), p.IsCycle →
    ((graphs j).vertexCount:ℝ) /
      (2*Real.exp (Real.sqrt (Real.log (graphs j).vertexCount))) ≤ p.length
  every_power_eventually : ∀ β : ℝ, β < 1 → ∃ J : ℕ, ∀ j, J ≤ j →
    ∀ v (p : ((graphs j).graph.deleted ∅).Walk v v), p.IsCycle →
      ((graphs j).vertexCount:ℝ)^β ≤ p.length

theorem family_properties (S : LiLi.Generalizations.BGS.ScalarInstance)
    (hgap : S.ceiling < 1) :
    NearLinearFamily.{u,v,w} (family S) (S.gapExponent/2)
      ((9:ℝ)^(S.gapExponent/2)) S.ceiling := by
  have strict (j : ℕ) : (family S j).ceiling < 1 := by
    rw [family_ceiling]
    exact pow_lt_one₀ S.ceiling_pos.le hgap (by positivity)
  have hsim : SimultaneousFamily.{u,v} 0 (family S) (S.gapExponent/2)
      ((9:ℝ)^(S.gapExponent/2)) := {
    exponent_pos := by have := S.gapExponent_pos hgap; positivity
    prefactor_pos := Real.rpow_pos_of_pos (by norm_num) _
    unbounded := family_unbounded S hgap
    bipartite := family_bipartite S
    girth := by
      intro j v p hp
      have h := (S.iterate j).uniformSubdivision_girth
        (length (S.iterate j).vertexCount) (length_bounds _).1 p hp
      have hL := (length_bounds (S.iterate j).vertexCount).1
      have hp1 : (1:ℕ) ≤ p.length := (by omega : 1 ≤ length (S.iterate j).vertexCount).trans h
      simpa using (show (1:ℝ) ≤ p.length by exact_mod_cast hp1)
    routing := family_routing S hgap
    finite_protocols := fun j r hr0 hr1 => (family S j).finite_rates_approach_one r hr0 hr1
    group_capacity := by intro j A _ _ _; exact (family S j).symbol_capacity_one
    group_region := by intro j A _ _ _; exact (family S j).symbol_region_cube
    field_capacity := by intro j F _ _; exact (family S j).field_linear_capacity_one
    field_region := by intro j F _ _; exact (family S j).field_linear_region_cube }
  have hpaper : PaperSimultaneousFamily.{u,v} 0 (family S) (S.gapExponent/2)
      ((9:ℝ)^(S.gapExponent/2)) S.ceiling := {
    toSimultaneousFamily := hsim
    seed_ceiling_pos := S.ceiling_pos
    seed_ceiling_lt_one := hgap
    exact_ceiling := family_ceiling S
    strict_ceiling := strict
    every_positive_block := fun j B hB =>
      LiLi.Generalizations.Further.ScalarInstance.every_positive_block _ B hB
    finite_separation := fun j =>
      LiLi.Generalizations.Further.ScalarInstance.explicit_finite_separation _ (strict j) }
  have hexact : ExactSimultaneousFamily.{u,v,w} 0 (family S) (S.gapExponent/2)
      ((9:ℝ)^(S.gapExponent/2)) S.ceiling := {
    toPaperSimultaneousFamily := hpaper
    symbol_region_exact := by intro j A _ _ _; exact scalar_symbol_region_exact (family S j)
    field_region_exact := by intro j F _; exact scalar_field_region_exact (family S j)
    arbitrary_field_capacity := by
      intro j F _; exact ArbitraryFieldCapacity.scalar_field_linear_capacity_one (family S j)
    arbitrary_field_closure := by
      intro j F _; exact ArbitraryFieldCapacity.scalar_field_linear_region_cube (family S j) }
  exact {
    toExactSimultaneousFamily := hexact
    near_linear_girth := fun j _ p hp => family_girth S j p hp
    every_power_eventually := family_eventual_power_girth S hgap }

/-- Unconditional near-linear-girth counterexample family, selected before every
alphabet and every eventual beta. Its positive polylog exponent is fixed once. -/
theorem near_linear_girth_families :
    ∃ (graphs : ℕ → LiLi.Generalizations.BGS.ScalarInstance) (c K ρ : ℝ),
      NearLinearFamily.{u,v,w} graphs c K ρ := by
  obtain ⟨S,hgap⟩ := exists_scalar_counterexample_seed
  exact ⟨family S,S.gapExponent/2,(9:ℝ)^(S.gapExponent/2),S.ceiling,
    family_properties S hgap⟩

#print axioms family_properties
#print axioms near_linear_girth_families

end LiLi.Further.NearLinearGirth
