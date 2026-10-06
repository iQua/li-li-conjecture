import Generalizations.Code.IntegralReductionMetric
import Generalizations.Code.UniversalInputFamily
import Generalizations.Code.IntegralSharedRelabel
import Generalizations.Graph.PositiveMetric
import SimpleReduction

/-! An unconditional concrete universal integer seed on the subcubic split graph.
Connected-component selection and metric subdivision are separate subsequent steps. -/
namespace LiLi.Generalizations.Code
open LiLi.InputFamily LiLi.WireNetwork LiLi.RoutingMetric
open LiLi.Generalizations.Graph
open scoped BigOperators

structure UniversalSplitSeed where
  N : ℕ
  M : ℕ
  circuit : Circuit N M
  coefficient : Fin M → ℤ
  perm : Equiv.Perm (Fin N)
  sign : Fin N → ℤ
  decode : ∀ r, sign r • IntegralCircuit.state circuit coefficient IntegralForm.basis M (perm r) =
    IntegralForm.basis r
  ell : Split.Edge circuit → ℤ
  dist : Fin N → ℤ
  ell_nonneg : ∀ e, 0 ≤ ell e
  dist_nonneg : ∀ i, 0 ≤ dist i
  paths : ∀ i, ∀ p : UWalk (Split.tail circuit) (Split.head circuit)
    (Split.input circuit i) (Split.output circuit (perm i)), dist i ≤ p.length ell
  surplus : (∑ e, ell e) < ∑ i, dist i

namespace UniversalSplitSeed
noncomputable def scalarInputEquiv (N : ℕ) : Fin N ≃ Fin 1 × Fin N where
  toFun r := (0,r)
  invFun r := r.2
  left_inv _ := rfl
  right_inv r := Prod.ext (Subsingleton.elim _ _) rfl

noncomputable def scalarCode (S : UniversalSplitSeed) :
    CausalIntegralCode (Split.graph S.circuit) (Split.input S.circuit)
      (fun i => Split.output S.circuit (S.perm i)) (1+2*S.M) :=
  ((SplitPipeline.finiteCode S.circuit S.coefficient 1 S.perm S.sign S.decode).reindexSessions
    (scalarInputEquiv S.N)).withTerminals _ _ (fun _ => rfl) (fun _ => rfl)

theorem scalarCode_edge_bijective (S : UniversalSplitSeed) : Function.Bijective S.scalarCode.edge :=
  SplitPipeline.scalar_edge_bijective S.circuit S.coefficient S.perm S.sign S.decode

theorem scalarCode_direction (S : UniversalSplitSeed) (e : Fin S.scalarCode.eventCount) :
    S.scalarCode.direction e = false := rfl

noncomputable def positive (S : UniversalSplitSeed) : UniversalSplitSeed :=
  { S with
    ell := PositiveMetric.repair S.ell
    dist := fun i => PositiveMetric.factor (Split.Edge S.circuit)*S.dist i
    ell_nonneg := fun e => le_of_lt (PositiveMetric.repaired_positive S.ell S.ell_nonneg e)
    dist_nonneg := fun i => mul_nonneg (le_of_lt PositiveMetric.factor_pos) (S.dist_nonneg i)
    paths := PositiveMetric.distance_lower _ _ S.ell _ _ S.dist S.paths
    surplus := PositiveMetric.strict_budget S.ell S.dist S.surplus }

theorem positive_lengths (S : UniversalSplitSeed) (e : Split.Edge S.positive.circuit) :
    0 < S.positive.ell e := PositiveMetric.repaired_positive S.ell S.ell_nonneg e
end UniversalSplitSeed

namespace IntegralReduction
open LiLi.Generalizations.Code.IntegralLiftCircuit
open LiLi.Generalizations.Code.IntegralCodeCircuit
open LiLi.Generalizations.Code.IntegralPhaseBridge
open LiLi.SimpleReduction LiLi.PhaseMetric
set_option maxHeartbeats 2000000
variable {V E I : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)

noncomputable def splitSeedOfInput (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24*T < b) (cut_gap : 24*T*F.card < Fintype.card I) : UniversalSplitSeed := by
  classical
  let W := compiledCircuit C
  let D := compiledTags C
  let selected := D.toPhysicalTags.selected F
  let ellOld : W.Edge → ℤ := edgeLength (selected := selected) W
  let dist : Fin (Fintype.card (FullReg C)) → ℤ :=
    lowerDistance (M := (word (swapPhases C)).length) (designated C)
  have hhop : 2*countCrossPhases (swapPhases C) < b := by rw [count_swapPhases]; omega
  have oldLower := realized_path_lower W (D.realization F) (compiledPerm C) (designated C) b
    (compiled_deleted_distance C F b hd) hhop
  refine {
    N := Fintype.card (FullReg C)
    M := (word (swapPhases C)).length
    circuit := W
    coefficient := compiledCoefficients C
    perm := compiledPerm C
    sign := compiledSign C
    decode := compiled_decode_rows C
    ell := Split.inheritedLength W ellOld
    dist := dist
    ell_nonneg := ?_
    dist_nonneg := lowerDistance_nonneg (designated C)
    paths := ?_
    surplus := ?_ }
  · intro e
    cases e with
    | inl e => exact edgeLength_nonneg W e
    | inr q => exact le_rfl
  · intro i p
    exact Split.inherited_distance_lower W ellOld (Split.input W i)
      (Split.output W (compiledPerm C i)) (dist i) (oldLower i) p
  · rw [Split.inherited_budget]
    have hQ := concrete_metric_budget W selected
    change (∑ e : W.Edge, ellOld e) =
      (Fintype.card (FullReg C) : ℤ)*((word (swapPhases C)).length+1)+4*selected.card at hQ
    have hH : (∑ i, dist i) = (routingH C : ℤ) := by
      simp [dist, lowerDistance, routingH, Finset.sum_add_distrib, mul_comm, mul_add]
    rw [hQ,hH]
    have hm : selected.card ≤ 12*T*F.card := by
      calc
        _ ≤ countCrossPhases (swapPhases C)*F.card := D.cut_gate_count_le F
        _ = 12*T*F.card := by rw [count_swapPhases]
    have hmZ : (selected.card : ℤ) ≤ 12*T*F.card := by exact_mod_cast hm
    have hcZ : (24*T*F.card : ℤ) < Fintype.card I := by exact_mod_cast cut_gap
    simp only [routingH, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
end IntegralReduction

/-- No universal input-code, decoder-row or physical phase premise remains. -/
theorem exists_universal_split_seed : Nonempty UniversalSplitSeed := by
  classical
  obtain ⟨U,C,hd,hcard⟩ := UniversalInputFamily.exists_h3_universal_input
  have hf : 0 < U.base.cut.card := Finset.card_pos.mpr U.base.cut_nonempty
  have hcut : 24*13122*U.base.cut.card < Fintype.card U.base.I := by nlinarith
  exact ⟨IntegralReduction.splitSeedOfInput C U.base.cut 390625 hd (by norm_num) hcut⟩

#print axioms UniversalSplitSeed.scalarCode
#print axioms UniversalSplitSeed.scalarCode_edge_bijective
#print axioms IntegralReduction.splitSeedOfInput
#print axioms exists_universal_split_seed
end LiLi.Generalizations.Code
