import SimpleReduction
import ConnectedWitness

/-! Complete graph-convention closure of the conditional reduction. An actual
causal input satisfying the explicit distance/cut inequalities yields a finite
connected simple network and a finite exact binary-linear protocol beating all
fractional routing in the formalized path model. -/
namespace LiLi.CompleteReduction

open LiLi.InputFamily LiLi.LiftCircuit LiLi.CodeCircuit LiLi.PhaseBridge LiLi.Reduction
open LiLi.WireNetwork LiLi.PhaseMetric LiLi.RoutingMetric LiLi.SimpleReduction
open LiLi.ConnectedWitness
open scoped BigOperators

variable {V E I : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

set_option maxHeartbeats 2000000 in
noncomputable def counterexampleOfInput
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24*T < b) (cut_gap : 24*T*F.card < Fintype.card I) : FiniteSeparation := by
  classical
  let W := compiledCircuit C
  let D := compiledTags C hShared
  let selected := D.toPhysicalTags.selected F
  let R := D.realization F
  let S := simpleProtocol C F
  let ellOld : W.Edge → ℤ := edgeLength (selected := selected) W
  let distOld : Fin (Fintype.card (FullReg C)) → ℤ :=
    lowerDistance (M := (word (swapPhases C)).length) (designated C)
  let ell : SubdivisionCode.Edge W → ℤ := fun e => ellOld e.1
  let dist : Fin (Fintype.card (FullReg C)) → ℝ := fun i => (2*distOld i : ℤ)
  have hellOld : ∀ e, 0 ≤ ellOld e := edgeLength_nonneg W
  have hdistOld : ∀ i, 0 ≤ distOld i := lowerDistance_nonneg (designated C)
  have hhop : 2*countCrossPhases (swapPhases C) < b := by
    rw [count_swapPhases]; omega
  have oldLower := realized_path_lower W R (compiledPerm C) (designated C) b
    (compiled_deleted_distance C F b hd) hhop
  have hpaths : ∀ i, ∀ p : UWalk (fun e => (SubdivisionCode.graph W).endpoint e false)
      (fun e => (SubdivisionCode.graph W).endpoint e true) (S.sessionSource i) (S.sessionSink i),
      dist i ≤ (p.length ell : ℝ) := by
    intro i p
    have hp := SubdivisionMetric.subdivision_walk_lower W.tail W.head ellOld hellOld
      (distOld i) (oldLower i) p
    change ((2*distOld i : ℤ) : ℝ) ≤ (p.length (fun e => ellOld e.1) : ℝ)
    exact_mod_cast hp
  have hQold : (∑ e : W.Edge, (ellOld e : ℝ)) =
      (Fintype.card (FullReg C) : ℝ)*((word (swapPhases C)).length+1)+4*selected.card := by
    have hz := concrete_metric_budget W selected
    change (∑ e : W.Edge, ellOld e) =
      (Fintype.card (FullReg C) : ℤ)*((word (swapPhases C)).length+1)+4*selected.card at hz
    exact_mod_cast hz
  have hm : selected.card ≤ 12*T*F.card := by
    calc
      _ ≤ countCrossPhases (swapPhases C)*F.card := D.cut_gate_count_le F
      _ = 12*T*F.card := by rw [count_swapPhases]
  have hmR : (selected.card : ℝ) ≤ 12*T*F.card := by exact_mod_cast hm
  have hQ : (∑ e : SubdivisionCode.Edge W, (ell e : ℝ)) ≤ 2*(routingQ C F : ℝ) := by
    have hsum : (∑ e : SubdivisionCode.Edge W, (ell e : ℝ)) = 2*∑ e : W.Edge, (ellOld e : ℝ) := by
      simp [ell, Fintype.sum_prod_type, two_mul, Finset.sum_add_distrib]
    rw [hsum,hQold]
    simp only [routingQ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    nlinarith only [hmR]
  have hHold : (∑ i : Fin (Fintype.card (FullReg C)), (distOld i : ℝ)) = (routingH C : ℝ) := by
    simp [distOld, lowerDistance, routingH, Finset.sum_add_distrib, mul_comm, mul_add]
  have hH : (∑ i, dist i) = 2*(routingH C : ℝ) := by
    simp only [dist, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat, ← Finset.mul_sum, hHold]
  have gap := routing_gap C F cut_gap
  have hHpos : (0 : ℝ) < routingH C := by exact_mod_cast (show 0 < routingH C by omega)
  have hbase : (routingQ C F : ℝ) < (S.rate : ℝ)*(routingH C : ℝ) := by
    apply (div_lt_iff₀ hHpos).mp
    have hsep := Reduction.finite_block_ratio (routingQ C F) (routingH C)
      (2*((word (swapPhases C)).length+1)) gap
    change (routingQ C F : ℝ) / routingH C < ((simpleProtocol C F).rate : ℝ)
    rw [simpleProtocol_rate C F]
    simpa only [simpleBlockLength, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one] using hsep
  have hgap : (∑ e : SubdivisionCode.Edge W, (ell e : ℝ)) < (S.rate : ℝ)*∑ i, dist i := by
    rw [hH]
    nlinarith only [hQ, hbase]
  have hB : 0 < simpleBlockLength C F := by unfold simpleBlockLength; omega
  refine fromCertificate S hB (by omega)
    (SubdivisionCode.simple_incidence W) ?_ ell dist (fun e => hellOld e.1) ?_ hpaths hgap
  · intro i
    exact ComponentCode.wire_reach_to_subdivision W
      (W.demand_connected_of_permutation (compiledPerm C) (compiled_permutation C) i)
  · intro i
    change (0 : ℝ) ≤ ((2*distOld i : ℤ) : ℝ)
    exact_mod_cast (show (0 : ℤ) ≤ 2*distOld i by have := hdistOld i; omega)

#print axioms counterexampleOfInput

end LiLi.CompleteReduction
