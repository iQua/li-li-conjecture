import V2.CapacityCompletion
import V2.Relaxed165Witness

/-! Exact coding capacity `1/7` of the 165-vertex witness with 2108 sessions.

Upper bound: site 0 has exactly five incident cables and originates 35
independent sessions whose sinks are elsewhere. By the singleton-cut
transcript bound of `CapacityCompletion`, every deterministic fixed-schedule
binary protocol in the extensional model `LocalBinaryCode` with `B` bits per
session in `T` rounds satisfies `35 * B ≤ 5 * T`, that is `7 * B ≤ T`.
No linearity is assumed.

Lower bound: the strided frame codes of `Relaxed165Witness` deliver `B` bits
per session in `7 * (B - 1) + 154` rounds, so their rates approach `1/7`.

`capacityInvStride` is the stride-`s` analogue of `capacityOne`. -/

namespace V2.Completion
open LiLi.InputFamily
open scoped BigOperators

/-- A fixed additive delay is negligible at any positive integer frame stride. -/
theorem strided_rates_cofinal {s : Nat} (hs : 0 < s) (delay : Nat) {u : ℝ}
    (hu : u < 1 / (s : ℝ)) :
    ∃ B : Nat, u < (B : ℝ) / ((s : ℝ) * B + delay) := by
  have hS : (0 : ℝ) < s := by exact_mod_cast hs
  have hus : u * s < 1 := by
    have := (lt_div_iff₀ hS).mp hu
    linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (max (0 : ℝ) (u * delay / (1 - u * s)))
  have hbpos : (0 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hdiv : u * delay / (1 - u * s) < (B : ℝ) := (le_max_right _ _).trans_lt hB
  have hh : u * delay < (B : ℝ) * (1 - u * s) := (div_lt_iff₀ (by linarith)).mp hdiv
  have hden : (0 : ℝ) < (s : ℝ) * B + delay := by positivity
  refine ⟨B, (lt_div_iff₀ hden).mpr ?_⟩
  nlinarith

section Rates
variable {V E : Type*} (G : EdgeGraph V E) {K : Nat} (source sink : Fin K → V)

/-- Exact supremum `1/s` for arbitrary deterministic and binary-linear codes:
every protocol needs at least `s` rounds per bit of every session, and block
codes with frame stride `s` and bounded additive delay exist. -/
theorem capacityInvStride (s delay : Nat) (hs : 0 < s)
    (upper : ∀ B T : Nat, LocalBinaryCode G
      (fun i : Fin B × Fin K => source i.2)
      (fun i : Fin B × Fin K => sink i.2) T → s * B ≤ T)
    (codes : ∀ B : Nat, ∃ T : Nat, 0 < T ∧ T ≤ s * B + delay ∧
      ∃ C : CausalBinaryCode G
        (fun i : Fin B × Fin K => source i.2)
        (fun i : Fin B × Fin K => sink i.2) T, C.SharedCapacity) :
    IsLUB (deterministicRates G source sink) (1 / (s : ℝ)) ∧
      IsLUB (LiLi.ThroughputOne.achievableRates G source sink) (1 / (s : ℝ)) := by
  have hS : (0 : ℝ) < s := by exact_mod_cast hs
  have upperRate : ∀ B T : Nat, s * B ≤ T → (B : ℝ) / T ≤ 1 / (s : ℝ) := by
    intro B T h
    by_cases ht : T = 0
    · subst ht
      simp
    · have hT : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero ht
      rw [div_le_div_iff₀ hT hS]
      have h' : ((s * B : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
  have lowerRate : ∀ (u : ℝ), u < 1 / (s : ℝ) →
      ∃ B T : Nat, 0 < T ∧ u < (B : ℝ) / T ∧
        ∃ C : CausalBinaryCode G
          (fun i : Fin B × Fin K => source i.2)
          (fun i : Fin B × Fin K => sink i.2) T, C.SharedCapacity := by
    intro u hu
    obtain ⟨B, hB⟩ := strided_rates_cofinal hs delay hu
    obtain ⟨T, hTpos, hT, C, hC⟩ := codes B
    refine ⟨B, T, hTpos, ?_, C, hC⟩
    have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
    have hTle : (T : ℝ) ≤ (s : ℝ) * B + delay := by exact_mod_cast hT
    exact hB.trans_le (div_le_div_of_nonneg_left (Nat.cast_nonneg B) hTr hTle)
  constructor
  · constructor
    · intro r hr
      obtain ⟨B, T, _, ⟨C⟩, rfl⟩ := hr
      exact upperRate B T (upper B T C)
    · intro u hu
      by_contra hn
      obtain ⟨B, T, hTpos, hlt, C, hC⟩ := lowerRate u (lt_of_not_ge hn)
      have hm : (B : ℝ) / T ∈ deterministicRates G source sink :=
        ⟨B, T, hTpos, ⟨LocalBinaryCode.ofLinear C hC⟩, rfl⟩
      exact (not_lt_of_ge (hu hm)) hlt
  · constructor
    · intro r hr
      obtain ⟨B, T, C, hC, rfl⟩ := hr
      exact upperRate B T (upper B T (LocalBinaryCode.ofLinear C hC))
    · intro u hu
      by_contra hn
      obtain ⟨B, T, _, hlt, C, hC⟩ := lowerRate u (lt_of_not_ge hn)
      have hm : (B : ℝ) / T ∈ LiLi.ThroughputOne.achievableRates G source sink :=
        ⟨B, T, C, hC, rfl⟩
      exact (not_lt_of_ge (hu hm)) hlt

end Rates

#print axioms capacityInvStride
end V2.Completion

namespace V2.Relaxed165
open LiLi.InputFamily
open V2.Completion
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cutCable (p : Fin 5) : Cable := Fin.ofNat 349 (#[0,1,2,9,16][p.val]!)

/-- The 35 session labels whose source is site 0. -/
private def cutLabel (p : Fin 35) : Name :=
  Fin.ofNat 2108 (#[0,1,2,3,38,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,
    96,97,98,99,100,101,138,139,140,141,142,143][p.val]!)

/- The four cut-data checks below are evaluated by the kernel. -/
private theorem cutLabelInjective : Function.Injective cutLabel := by decide +kernel
private theorem cutCovers : ∀ e : Cable, ∀ b : Bool, physicalGraph.endpoint e b = (0 : Vertex) →
    ∃ p : Fin 5, cutCable p = e := by decide +kernel
private theorem cutSources : ∀ p : Fin 35, sourceSite (cutLabel p) = (0 : Vertex) := by
  decide +kernel
private theorem cutSinks : ∀ p : Fin 35, sinkSite (cutLabel p) ≠ (0 : Vertex) := by
  decide +kernel

private def selectedFrames (B : Nat) : (Fin B × Fin 35) ↪ (Fin B × Name) :=
  (Function.Embedding.refl (Fin B)).prodMap ⟨cutLabel, cutLabelInjective⟩

/-- Every deterministic fixed-schedule binary protocol on the physical graph
needs at least seven rounds per bit of every session. -/
theorem anyDeterministicBlockBound (B T : Nat)
    (C : LocalBinaryCode physicalGraph
      (fun i : Fin B × Name => sourceSite i.2)
      (fun i : Fin B × Name => sinkSite i.2) T) : 7 * B ≤ T := by
  have h := LocalBinaryCode.singletonCutBound C (0 : Vertex) cutCable cutCovers
    (selectedFrames B) (fun p => cutSources p.2) (fun p => cutSinks p.2)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Exact coding capacity `1/7` for deterministic and binary-linear codes. -/
theorem exactCodingCapacity :
    IsLUB (deterministicRates physicalGraph sourceSite sinkSite) ((1 : ℝ) / 7) ∧
      IsLUB (LiLi.ThroughputOne.achievableRates physicalGraph sourceSite sinkSite)
        ((1 : ℝ) / 7) := by
  have h := capacityInvStride physicalGraph sourceSite sinkSite 7 154 (by decide)
    anyDeterministicBlockBound (fun B =>
      ⟨7 * (B - 1) + 154, by omega, by omega,
        V2.StridedFrames.shiftedCode scalarCode B 7 (by decide) scalarEdgeResidueInjective,
        V2.StridedFrames.shifted_shared scalarCode B 7 (by decide) scalarEdgeResidueInjective⟩)
  exact_mod_cast h

/-- The exact ratio of coding capacity `1/7` to routing optimum `563/3942`. -/
theorem exactRateRatio : ((1 : ℝ) / 7) / ((563 : ℝ) / 3942) = (3942 : ℝ) / 3941 := by
  norm_num

#print axioms anyDeterministicBlockBound
#print axioms exactCodingCapacity
end V2.Relaxed165
