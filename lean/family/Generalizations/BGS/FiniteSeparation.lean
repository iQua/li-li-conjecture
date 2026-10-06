import Mathlib.Data.ZMod.Basic
import Generalizations.BGS.FinalFamily

/-!
# Finite-block separation statements

Composite declarations assembled from already-verified components:

* `ScalarInstance.finite_block_beats_routing`: on any scalar instance whose certified
  ceiling is below one, some finite block protocol has rate strictly above every feasible
  fractional routing rate (item 5 of Theorem VI.2, for one instance).
* `simultaneous_polynomial_girth_families_with_separation`: the final family theorem
  together with that separation on every member of the same family.
* `exists_finite_binary_counterexample`: Theorem III.1. A scalar instance (connected,
  simple, maximum degree three, distinct leaf terminals, by the structure fields) and a
  block length `B` whose integer block protocol, interpreted over `ZMod 2`, is a
  field-linear causal code of rate `B/(B+T)` exceeding every feasible routing rate.

No new construction and no new mathematics: every step is one of the existing theorems
`exists_scalar_counterexample_seed`, `iterate_ceiling`, `betaFamily_ceiling`,
`finite_rates_approach_one`, `routingFeasible_ceiling`, `betaFamily_properties`, and
`toSymbol_isFieldLinear`.
-/

universe u v

namespace LiLi.Generalizations.BGS

open LiLi.Generalizations.Code

namespace ScalarInstance

theorem iterate_ceiling_lt_one (S : ScalarInstance) (hgap : S.ceiling < 1) (n : ℕ) :
    (S.iterate n).ceiling < 1 := by
  rw [iterate_ceiling]
  exact pow_lt_one₀ (S.ceiling_pos).le hgap (pow_ne_zero n two_ne_zero)

theorem betaFamily_ceiling_lt_one (S : ScalarInstance) (hgap : S.ceiling < 1)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    (S.betaFamily β hβ hβ1 n).ceiling < 1 := by
  rw [betaFamily_ceiling]
  exact S.iterate_ceiling_lt_one hgap n

/-- A finite block protocol whose rate is strictly above every feasible fractional
routing rate of the instance. -/
theorem finite_block_beats_routing (S : ScalarInstance) (hgap : S.ceiling < 1) :
    ∃ B : ℕ, 0 < B ∧ Nonempty (IntegralBlockProtocol S.graph S.k B (B+S.T)) ∧
      ∀ r : ℝ, S.RoutingFeasible r → r < (B:ℝ)/(B+S.T) := by
  obtain ⟨B, hB, hP, hlt⟩ := S.finite_rates_approach_one S.ceiling (S.ceiling_pos).le hgap
  exact ⟨B, hB, hP, fun r hr => lt_of_le_of_lt (S.routingFeasible_ceiling r hr) hlt⟩

end ScalarInstance

/-- Item 5 of Theorem VI.2 on every member of the witness family. -/
theorem betaFamily_finite_separation (S : ScalarInstance) (hgap : S.ceiling < 1)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∃ B : ℕ, 0 < B ∧
      Nonempty (IntegralBlockProtocol (S.betaFamily β hβ hβ1 n).graph
        (S.betaFamily β hβ hβ1 n).k B (B+(S.betaFamily β hβ hβ1 n).T)) ∧
      ∀ r : ℝ, (S.betaFamily β hβ hβ1 n).RoutingFeasible r →
        r < (B:ℝ)/(B+(S.betaFamily β hβ hβ1 n).T) :=
  (S.betaFamily β hβ hβ1 n).finite_block_beats_routing
    (S.betaFamily_ceiling_lt_one hgap hβ hβ1 n)

/-- The unconditional family theorem together with the finite-block separation
(item 5 of Theorem VI.2) on every member of the same family. -/
theorem simultaneous_polynomial_girth_families_with_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → β < 1 →
      ∃ (family : ℕ → ScalarInstance) (K : ℝ),
        SimultaneousFamily.{u,v} β family c K ∧
        ∀ n, ∃ B : ℕ, 0 < B ∧
          Nonempty (IntegralBlockProtocol (family n).graph (family n).k B (B+(family n).T)) ∧
          ∀ r : ℝ, (family n).RoutingFeasible r → r < (B:ℝ)/(B+(family n).T) := by
  obtain ⟨S, hgap⟩ := LiLi.Generalizations.Code.exists_scalar_counterexample_seed
  refine ⟨S.gapExponent, S.gapExponent_pos hgap, ?_⟩
  intro β hβ hβ1
  exact ⟨S.betaFamily β hβ hβ1, S.betaConstant β, betaFamily_properties S hgap β hβ hβ1,
    fun n => betaFamily_finite_separation S hgap hβ hβ1 n⟩

/-- Theorem III.1. The graph properties (connected, no parallel edges, maximum degree
three, distinct leaf terminals, unit shared capacity in the routing predicate) are the
fields of `ScalarInstance`; the integer block protocol interpreted over `ZMod 2` is a
field-linear causal code with `B` symbols per session in `B+T` rounds, and its rate is
strictly above every feasible fractional routing rate. -/
theorem exists_finite_binary_counterexample :
    ∃ (S : ScalarInstance) (B : ℕ) (hB : 0 < B),
      (∀ r : ℝ, S.RoutingFeasible r → r < (B:ℝ)/(B+S.T)) ∧
      ((S.blockProtocol B hB).code.toSymbol (A := ZMod 2)).IsFieldLinear := by
  obtain ⟨S, hgap⟩ := LiLi.Generalizations.Code.exists_scalar_counterexample_seed
  obtain ⟨B, hB, -, hlt⟩ := S.finite_block_beats_routing hgap
  exact ⟨S, B, hB, hlt, Code.CausalIntegralCode.toSymbol_isFieldLinear _⟩

end LiLi.Generalizations.BGS
