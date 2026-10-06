import LiftCircuit
import PhaseBridge
import WireCode

/-!
# Assembled causal-code-to-wire routing reduction

The input is an actual causal binary code on an edge-labelled undirected graph,
its shared capacity proof, and deleted-pair distance/cut-ratio inequalities.
The output circuit, all-register permutation, phases, marked budget and routing
obstruction are constructed. This file does not assert that the amplified input
family exists; that separate graph-product obligation remains visible.
-/
namespace LiLi.Reduction

open LiLi.InputFamily LiLi.CodeCircuit LiLi.LiftCircuit LiLi.PhaseBridge
open LiLi.PhaseMetric LiLi.RoutingMetric
open scoped BigOperators

variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

noncomputable def compiledCircuit := PhaseBridge.circuit (swapPhases C)
noncomputable def compiledPerm := encodedPerm (terminalPerm C)
noncomputable def compiledHost := encodedHost (fullHost C)

/-- The actual finite wire circuit acts on every workspace and logical input. -/
theorem compiled_permutation (x : Fin (Fintype.card (FullReg C)) → InputFamily.Bit)
    (i : Fin (Fintype.card (FullReg C))) :
    (compiledCircuit C).state x (word (swapPhases C)).length (compiledPerm C i) = x i := by
  apply circuit_permutation
  intro y r
  simpa only [word_eq_flatten, flatten_swapPhases] using swapWord_permutation C y r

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

noncomputable def compiledTags (hShared : C.SharedCapacity) :=
  layerTags (fullHost C) G.endpoint (swapPhases C) (swapPhases_valid C hShared)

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
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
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
  let D := compiledTags C hShared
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
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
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
  let D := compiledTags C hShared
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

/-- Finite block length selected from the uniform metric certificate; the
number of demands remains the number of registers, independently of B. -/
noncomputable def separatingBlockLength (F : Finset E) : ℕ :=
  (word (swapPhases C)).length * routingQ C F + 1

theorem finite_block_ratio (Q H D : ℕ) (hgap : Q < H) :
    (Q : ℝ) / H < ((D*Q+1 : ℕ) : ℝ) / (((D*Q+1 : ℕ) : ℝ) + D) := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst Q
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero, Nat.cast_one, zero_div]
    positivity
  · exact finite_block_separation Q H D hQ hgap

theorem separating_block_rate (F : Finset E)
    (cut_gap : 24 * T * F.card < Fintype.card I) :
    (routingQ C F : ℝ) / routingH C <
      (separatingBlockLength C F : ℝ) /
        (separatingBlockLength C F + (word (swapPhases C)).length) := by
  exact finite_block_ratio (routingQ C F) (routingH C) (word (swapPhases C)).length
    (routing_gap C F cut_gap)

/-- An actual finite block protocol on the constructed wire graph. Its number
of unicast sessions is N; B indexes bits within each of those messages. -/
noncomputable def separatingProtocol (F : Finset E) :
    WireCode.BlockProtocol (WireCode.graph (compiledCircuit C))
      (Fintype.card (FullReg C)) (separatingBlockLength C F)
      (separatingBlockLength C F + (word (swapPhases C)).length) :=
  WireCode.blockProtocol (compiledCircuit C) (separatingBlockLength C F)
    (compiledPerm C) (compiled_permutation C)

@[simp] theorem separatingProtocol_rate (F : Finset E) :
    ((separatingProtocol C F).rate : ℝ) =
      (separatingBlockLength C F : ℝ) /
        (separatingBlockLength C F + (word (swapPhases C)).length) := by
  simp [WireCode.BlockProtocol.rate]

/-- End-to-end conditional reduction: a real finite block code on the newly
constructed undirected wire graph beats *every* shared-capacity fractional
routing. The only non-routing assumptions describe the given physical input
code, its deleted own-pair distance, and its numerical cut ratio.

The constructed graph need not yet be connected or simple. No existence of
an amplified physical input is asserted by this conditional theorem. -/
theorem finite_protocol_beats_routing [DecidableEq E]
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24 * T < b) (cut_gap : 24 * T * F.card < Fintype.card I)
    (P : Fin (Fintype.card (FullReg C)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (compiledCircuit C).tail (compiledCircuit C).head
      ((compiledCircuit C).input i) ((compiledCircuit C).output (compiledPerm C i)))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r < ((separatingProtocol C F).rate : ℝ) := by
  have hbound := compiled_wire_fractional_rate_bound C hShared F b hd hop_gap
    P route flow r flow_nonneg demand shared_capacity
  have hgap := routing_gap C F cut_gap
  have hH : (0 : ℝ) < routingH C := by exact_mod_cast (show 0 < routingH C by omega)
  have hr : r ≤ (routingQ C F : ℝ) / routingH C := (le_div_iff₀ hH).2 hbound
  rw [separatingProtocol_rate]
  exact hr.trans_lt (separating_block_rate C F cut_gap)

#print axioms compiled_permutation
#print axioms compiled_deleted_distance
#print axioms compiled_wire_fractional_rate_lt_one
#print axioms compiled_wire_fractional_rate_bound
#print axioms separating_block_rate
#print axioms separatingProtocol
#print axioms finite_protocol_beats_routing

end LiLi.Reduction
