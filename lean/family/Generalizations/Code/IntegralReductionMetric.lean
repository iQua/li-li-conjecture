import Generalizations.Code.IntegralCompiledDecode
import Generalizations.Graph.SplitRouting
import RoutingMetric

/-! The original all-undirected-walk metric reduction applied to the actual integer compiler. -/
namespace LiLi.Generalizations.Code.IntegralReduction
set_option maxHeartbeats 2000000
open LiLi.InputFamily LiLi.Generalizations.Code.IntegralCodeCircuit
open LiLi.Generalizations.Code.IntegralLiftCircuit
open LiLi.Generalizations.Code.IntegralPhaseBridge
open LiLi.PhaseMetric LiLi.RoutingMetric
open scoped BigOperators
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)
noncomputable def compiledHost := encodedHost (fullHost C)

noncomputable def logicalSource (i : I) : Fin (Fintype.card (FullReg C)) :=
  Fintype.equivFin (FullReg C) (sreg C i)

theorem logicalSource_injective : Function.Injective (logicalSource C) := by
  intro i j h
  have he := (Fintype.equivFin (FullReg C)).injective h
  simpa only [sreg, Sum.inr.injEq, Sum.inl.injEq] using he

noncomputable def designated : Finset (Fin (Fintype.card (FullReg C))) :=
  Finset.univ.image (logicalSource C)

@[simp] theorem designated_card : (designated C).card = Fintype.card I := by
  rw [designated, Finset.card_image_of_injective _ (logicalSource_injective C)]
  simp

@[simp] theorem host_logicalSource (i : I) : compiledHost C (logicalSource C i) = source i := by
  simp [compiledHost, logicalSource, encodedHost, fullHost, sreg]

@[simp] theorem host_permuted_logicalSource (i : I) :
    compiledHost C (compiledPerm C (logicalSource C i)) = sink i := by
  simp [compiledHost, compiledPerm, encodedHost, encodedPerm, logicalSource,
    terminalPerm, fullHost, sreg]

noncomputable def compiledTags :=
  layerTags (fullHost C) G.endpoint (swapPhases C) (swapPhases_valid C)

/-- Physical deleted-distance assumptions transfer to precisely the logical S demands. -/
theorem compiled_deleted_distance [DecidableEq E] (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b) :
    ∀ i ∈ designated C,
      ∀ p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true)
        (compiledHost C i) (compiledHost C (compiledPerm C i)),
      p.marks (PhysicalTags.cutFlag F) = 0 → b ≤ p.hops := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have allowed : ∀ e, PhysicalTags.cutFlag F e = 0 →
      (G.deleted (F : Set E)).Adj (G.endpoint e false) (G.endpoint e true) := by
    intro e he
    have hnot : e ∉ F := by simpa [PhysicalTags.cutFlag] using he
    exact ⟨e,hnot,Or.inl ⟨rfl,rfl⟩⟩
  have hphys := deleted_distance_from_simpleGraph (G.deleted (F : Set E))
    (PhysicalTags.cutFlag F) allowed b (hd j)
  rw [host_logicalSource C j, host_permuted_logicalSource C j]
  exact hphys

/-- Full routing obstruction for the *constructed* circuit: no LUJ, global path
projection, temporal-sum, marked-count or desired rate bound is assumed. -/
theorem compiled_wire_fractional_rate_lt_one [DecidableEq E]
    (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24 * T < b) (cut_gap : 24 * T * F.card < Fintype.card I)
    (P : Fin (Fintype.card (FullReg C)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (compiledCircuit C).tail (compiledCircuit C).head
      ((compiledCircuit C).input i) ((compiledCircuit C).output (compiledPerm C i)))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) : r < 1 := by
  let D := compiledTags C
  refine realized_wire_routing_strict (compiledCircuit C) (compiledHost C)
    (PhysicalTags.cutFlag F) (D.toPhysicalTags.selected F)
    (countCrossPhases (swapPhases C)) (D.realization F)
    (compiledPerm C) (designated C) b (compiled_deleted_distance C F b hd)
    ?_ ?_ P route flow r flow_nonneg demand shared_capacity
  · rw [count_swapPhases]
    omega
  · have hm := D.cut_gate_count_le F
    have hm' : (D.toPhysicalTags.selected F).card ≤ 12 * T * F.card := by
      calc
        _ ≤ countCrossPhases (swapPhases C) * F.card := hm
        _ = 12 * T * F.card := by rw [count_swapPhases]
    rw [designated_card]
    nlinarith

noncomputable def routingQ (F : Finset E) : ℕ :=
  Fintype.card (FullReg C) * ((word (swapPhases C)).length + 1) + 48 * T * F.card

noncomputable def routingH : ℕ :=
  Fintype.card (FullReg C) * ((word (swapPhases C)).length + 1) + 2 * Fintype.card I

theorem routing_gap (F : Finset E) (cut_gap : 24 * T * F.card < Fintype.card I) :
    routingQ C F < routingH C := by
  unfold routingQ routingH
  nlinarith

/-- A uniform rational upper bound, strong enough to compare with a finite block code. -/
theorem compiled_wire_fractional_rate_bound [DecidableEq E]
    (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24 * T < b)
    (P : Fin (Fintype.card (FullReg C)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (compiledCircuit C).tail (compiledCircuit C).head
      ((compiledCircuit C).input i) ((compiledCircuit C).output (compiledPerm C i)))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * (routingH C : ℝ) ≤ (routingQ C F : ℝ) := by
  let D := compiledTags C
  have hhop : 2 * countCrossPhases (swapPhases C) < b := by
    rw [count_swapPhases]; omega
  have hbound := realized_wire_routing_bound (compiledCircuit C) (compiledHost C)
    (PhysicalTags.cutFlag F) (D.toPhysicalTags.selected F)
    (countCrossPhases (swapPhases C)) (D.realization F)
    (compiledPerm C) (designated C) b (compiled_deleted_distance C F b hd)
    hhop P route flow r flow_nonneg demand shared_capacity
  have hm : (D.toPhysicalTags.selected F).card ≤ 12 * T * F.card := by
    calc
      _ ≤ countCrossPhases (swapPhases C) * F.card := D.cut_gate_count_le F
      _ = 12 * T * F.card := by rw [count_swapPhases]
  have hmR : ((D.toPhysicalTags.selected F).card : ℝ) ≤ 12 * T * F.card := by
    exact_mod_cast hm
  simp only [designated_card] at hbound
  simp only [routingQ, routingH, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

theorem routing_ratio_lt_one (F : Finset E)
    (cut_gap : 24 * T * F.card < Fintype.card I) :
    (routingQ C F : ℝ) / routingH C < 1 := by
  have hgap := routing_gap C F cut_gap
  have hH : (0 : ℝ) < routingH C := by exact_mod_cast (show 0 < routingH C by omega)
  apply (div_lt_one hH).2
  exact_mod_cast hgap


#print axioms compiled_deleted_distance
#print axioms compiled_wire_fractional_rate_bound
end LiLi.Generalizations.Code.IntegralReduction
