import Generalizations.BGS.FinalFamily

/-!
Paper-shaped corollaries for the pinned finite counterexample and simultaneous
family statements. This is a statement-coverage repair, not a new amplification
principle. Every protocol below retains the scalar instance's canonical terminals.
-/

namespace LiLi.Generalizations.Further

open LiLi.Generalizations.Code LiLi.Generalizations.BGS

namespace ScalarInstance

/-- A block protocol on exactly the scalar instance's source/sink sessions. -/
def Canonical {S : BGS.ScalarInstance} {B : ℕ}
    (P : IntegralBlockProtocol S.graph S.k B (B + S.T)) : Prop :=
  (∀ i, P.sessionSource i = Sum.inl (i, false)) ∧
  (∀ i, P.sessionSink i = Sum.inl (i, true))

theorem blockProtocol_canonical (S : BGS.ScalarInstance) (B : ℕ) (hB : 0 < B) :
    Canonical (S.blockProtocol B hB) := ⟨fun _ => rfl, fun _ => rfl⟩

/-- Every positive block length is realized, before an alphabet is chosen. -/
theorem every_positive_block (S : BGS.ScalarInstance) (B : ℕ) (hB : 0 < B) :
    ∃ P : IntegralBlockProtocol S.graph S.k B (B + S.T),
      Canonical P ∧ (P.toBinary.rate : ℝ) = (B : ℝ) / (B + S.T) := by
  refine ⟨S.blockProtocol B hB, blockProtocol_canonical S B hB, ?_⟩
  simp [IntegralBlockProtocol.toBinary_rate, IntegralBlockProtocol.rate]

/-- The paper's explicit integer block length, with no asymptotic choice. -/
def separatingBlock (S : BGS.ScalarInstance) : ℕ := S.m * S.T + 1

theorem separatingBlock_pos (S : BGS.ScalarInstance) : 0 < separatingBlock S := by
  unfold separatingBlock
  omega

theorem separatingBlock_above_ceiling (S : BGS.ScalarInstance) (hgap : S.ceiling < 1) :
    S.ceiling < (separatingBlock S : ℝ) / (separatingBlock S + S.T) := by
  have hk : (0 : ℝ) < S.k := by exact_mod_cast S.k_pos
  have hb : (0 : ℝ) < S.b := by exact_mod_cast S.b_pos
  have hm : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
  have ht : (0 : ℝ) < S.T := by exact_mod_cast S.T_pos
  have hbudget : S.m < S.k * S.b := by
    have h : (S.m : ℝ) < S.k * S.b :=
      (div_lt_one (mul_pos hk hb)).mp hgap
    exact_mod_cast h
  have hdelta : (S.m : ℝ) + 1 ≤ S.k * S.b := by
    exact_mod_cast (show S.m + 1 ≤ S.k * S.b by omega)
  have hB : (separatingBlock S : ℝ) = (S.m : ℝ) * S.T + 1 := by
    simp [separatingBlock]
  have hBpos : (0 : ℝ) < separatingBlock S := by
    exact_mod_cast separatingBlock_pos S
  unfold BGS.ScalarInstance.ceiling
  apply (div_lt_div_iff₀ (mul_pos hk hb) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hdelta hBpos.le]

/-- A finite binary interpretation above every feasible common routing rate. -/
theorem explicit_finite_separation (S : BGS.ScalarInstance) (hgap : S.ceiling < 1) :
    ∃ P : IntegralBlockProtocol S.graph S.k (separatingBlock S)
        (separatingBlock S + S.T),
      Canonical P ∧
      (P.toBinary.rate : ℝ) = (separatingBlock S : ℝ) / (separatingBlock S + S.T) ∧
      S.ceiling < (P.toBinary.rate : ℝ) ∧
      ∀ r, S.RoutingFeasible r → r < (P.toBinary.rate : ℝ) := by
  obtain ⟨P, hcanonical, hrate⟩ := every_positive_block S _ (separatingBlock_pos S)
  refine ⟨P, hcanonical, hrate, ?_, ?_⟩
  · rw [hrate]
    exact separatingBlock_above_ceiling S hgap
  · intro r hr
    rw [hrate]
    exact (S.routingFeasible_ceiling r hr).trans_lt (separatingBlock_above_ceiling S hgap)

end ScalarInstance

/-- Dedicated wrapper for the paper's finite binary counterexample theorem.
The scalar instance carries the actual finite connected simple subcubic graph,
unit-capacity routing model, pairwise distinct leaf terminals, and exact code. -/
theorem finite_binary_counterexample :
    ∃ S : BGS.ScalarInstance, 0 < S.ceiling ∧ S.ceiling < 1 ∧
      ∃ P : IntegralBlockProtocol S.graph S.k (ScalarInstance.separatingBlock S)
          (ScalarInstance.separatingBlock S + S.T),
        ScalarInstance.Canonical P ∧
        (P.toBinary.rate : ℝ) = (ScalarInstance.separatingBlock S : ℝ) /
          (ScalarInstance.separatingBlock S + S.T) ∧
        S.ceiling < (P.toBinary.rate : ℝ) ∧
        ∀ r, S.RoutingFeasible r → r < (P.toBinary.rate : ℝ) := by
  obtain ⟨S, hgap⟩ := exists_scalar_counterexample_seed
  exact ⟨S, S.ceiling_pos, hgap, ScalarInstance.explicit_finite_separation S hgap⟩

universe u v

/-- The paper's simultaneous family conclusion, including all blocks, all-index
strict ceilings, and a finite separated binary interpretation on each member. -/
structure PaperSimultaneousFamily (β : ℝ) (family : ℕ → BGS.ScalarInstance)
    (c K ρ : ℝ) : Prop extends SimultaneousFamily.{u,v} β family c K where
  seed_ceiling_pos : 0 < ρ
  seed_ceiling_lt_one : ρ < 1
  exact_ceiling : ∀ j, (family j).ceiling = ρ ^ (2 ^ j)
  strict_ceiling : ∀ j, (family j).ceiling < 1
  every_positive_block : ∀ j B, 0 < B →
    ∃ P : IntegralBlockProtocol (family j).graph (family j).k B (B + (family j).T),
      ScalarInstance.Canonical P ∧
      (P.toBinary.rate : ℝ) = (B : ℝ) / (B + (family j).T)
  finite_separation : ∀ j,
    ∃ P : IntegralBlockProtocol (family j).graph (family j).k
        (ScalarInstance.separatingBlock (family j))
        (ScalarInstance.separatingBlock (family j) + (family j).T),
      ScalarInstance.Canonical P ∧
      (P.toBinary.rate : ℝ) = (ScalarInstance.separatingBlock (family j) : ℝ) /
        (ScalarInstance.separatingBlock (family j) + (family j).T) ∧
      (family j).ceiling < (P.toBinary.rate : ℝ) ∧
      ∀ r, (family j).RoutingFeasible r → r < (P.toBinary.rate : ℝ)

theorem betaFamily_paper_properties (S : BGS.ScalarInstance) (hgap : S.ceiling < 1)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    PaperSimultaneousFamily.{u,v} β (S.betaFamily β hβ hβ1)
      S.gapExponent (S.betaConstant β) S.ceiling := by
  have strict : ∀ j, (S.betaFamily β hβ hβ1 j).ceiling < 1 := by
    intro j
    rw [BGS.ScalarInstance.betaFamily_ceiling, BGS.ScalarInstance.iterate_ceiling]
    exact pow_lt_one₀ S.ceiling_pos.le hgap (by positivity)
  exact {
    toSimultaneousFamily := betaFamily_properties S hgap β hβ hβ1
    seed_ceiling_pos := S.ceiling_pos
    seed_ceiling_lt_one := hgap
    exact_ceiling := fun j => (S.betaFamily_ceiling hβ hβ1 j).trans (S.iterate_ceiling j)
    strict_ceiling := strict
    every_positive_block := fun j B hB => ScalarInstance.every_positive_block _ B hB
    finite_separation := fun j => ScalarInstance.explicit_finite_separation _ (strict j) }

/-- Unconditional paper-shaped theorem. The single exponent and strict seed
ceiling are chosen before beta and before all group/field interpretations. -/
theorem simultaneous_polynomial_girth_families_paper :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        ∃ (family : ℕ → BGS.ScalarInstance) (K : ℝ),
          PaperSimultaneousFamily.{u,v} β family c K ρ := by
  obtain ⟨S, hgap⟩ := exists_scalar_counterexample_seed
  refine ⟨S.gapExponent, S.ceiling, S.gapExponent_pos hgap, S.ceiling_pos, hgap, ?_⟩
  intro β hβ hβ1
  exact ⟨S.betaFamily β hβ hβ1, S.betaConstant β,
    betaFamily_paper_properties S hgap β hβ hβ1⟩

#print axioms finite_binary_counterexample
#print axioms simultaneous_polynomial_girth_families_paper

end LiLi.Generalizations.Further
