import SharpBridge
import ProofOrdinary
import ProofQuick
import ProofHeavy
import Proof189
import Proof226
import ProofRemove
import ProofExtract
import ProofBind
import ProofSharp0
import ProofSharp1
import ProofSharp2
import ProofSharp3
import ProofSharp4
import ProofSharp5

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

namespace NineSites.Replay.Sharp
open Topo Checker Finset Filter

theorem charged : Completeness Charged := by
  apply complete_from_charges (d := actualExtract) (b := actualTable) (t := tracesText)
    acceptBind acceptOrdinary acceptQuick acceptHeavy accept189 accept226 acceptRemove acceptExtract
  exact six_paid acceptSharp0 acceptSharp1 acceptSharp2 acceptSharp3 acceptSharp4 acceptSharp5

/-!
The routing and success statements use the region, allocation and
monotonicity arguments from Region and Loss.Strong. The hypothesis on
the finite tables is discharged by the six decisions on the losses and
the eight decisions for the list and the extraction.
-/

theorem success_bound_two : SuccessBound 2 :=
  NineSites.successBound_two_of charged

open Classical in
theorem success_bound_two_pairs
    {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ]
    (hV : Fintype.card V ≤ 9) (P : Scheme V I τ) (hP : 0 < P.success)
    (G : SimpleGraph U) (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t)))
    (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * Real.logb 2 (Fintype.card (P.Sym t)) ≤ cap e) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ Real.logb 2 (Fintype.card (P.Msg i))) ∧
      (∀ p : Sym2 V, ∑ i with s(P.src i, P.dst i) = p, a i =
        max (∑ i with s(P.src i, P.dst i) = p, Real.logb 2 (Fintype.card (P.Msg i)) -
          2 * Real.logb 2 (1 / P.success)) 0) ∧
      Routable G ι P.src P.dst a cap := by
  set r : I → ℝ := fun i => Real.logb 2 (Fintype.card (P.Msg i)) with hr
  set l := Real.logb 2 (1 / P.success) with hl
  have hr0 : ∀ i, 0 ≤ r i := fun i =>
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  have hl0 : 0 ≤ l := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ hP, one_mul]
    exact P.success_le_one
  let R : Sym2 V → ℝ := fun p => ∑ i with s(P.src i, P.dst i) = p, r i
  have hR0 : ∀ p, 0 ≤ R p := fun p => sum_nonneg fun i _ => hr0 i
  let θ : Sym2 V → ℝ := fun p => max (R p - 2 * l) 0 / R p
  have hθ0 : ∀ p, 0 ≤ θ p := fun p => div_nonneg (le_max_right _ _) (hR0 p)
  have hθ1 : ∀ p, θ p ≤ 1 := fun p =>
    div_le_one_of_le₀ (max_le (by linarith) (hR0 p)) (hR0 p)
  let a : I → ℝ := fun i => r i * θ s(P.src i, P.dst i)
  have ha0 : ∀ i, 0 ≤ a i := fun i => mul_nonneg (hr0 i) (hθ0 _)
  have ha1 : ∀ i, a i ≤ r i := fun i => mul_le_of_le_one_right (hr0 i) (hθ1 _)
  have ha : ∀ p : Sym2 V, ∑ i with s(P.src i, P.dst i) = p, a i = max (R p - 2 * l) 0 := by
    intro p
    have e : ∑ i with s(P.src i, P.dst i) = p, a i = R p * θ p := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp only [a, (mem_filter.1 hi).2]
    rw [e]
    rcases (hR0 p).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_sub, max_eq_right (by linarith)]
    · exact mul_div_cancel₀ _ h0.ne'
  exact ⟨a, fun i => ⟨ha0 i, ha1 i⟩, ha, success_bound_two U V I τ hV P hP G ι walk cap hcap a
    ha0 ha1 fun p _ => (ha p).le⟩

open Classical in
theorem successBound_iff (C : ℝ) :
    SuccessBound C ↔ 2 ≤ C := by
  refine ⟨two_le_of_successBound, fun hC => ?_⟩
  intro U V I τ _ _ _ _ _ hV P hP G ι walk cap hcap a ha0 ha1 ha
  refine success_bound_two U V I τ hV P hP G ι walk cap hcap a ha0 ha1 fun p hp => ?_
  refine (ha p hp).trans (max_le_max ?_ le_rfl)
  have h1 : 0 ≤ Real.logb 2 (1 / P.success) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ hP, one_mul]
    exact P.success_le_one
  linarith [mul_le_mul_of_nonneg_right hC h1]

theorem coding_eq_routing_nine {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    (hV : Fintype.card V ≤ 9) (G : SimpleGraph U) (ι : V → U)
    (src dst : I → V) (cap : Sym2 U → ℝ) :
    zeroErrorRegion G ι src dst cap = routingRegion G ι src dst cap ∧
      vanishingErrorRegion G ι src dst cap = routingRegion G ι src dst cap := by
  have h1 : vanishingErrorRegion G ι src dst cap ⊆ routingRegion G ι src dst cap := by
    rintro R ⟨τ, i1, i2, P, N, walk, hs, hN, hcap, hR, hsucc⟩
    refine ⟨fun i => ge_of_tendsto' (hR i) fun k => div_nonneg (Real.log_natCast_nonneg _)
      (zero_le_one.trans (hN k)), ?_⟩
    exact routable_of_vanishing (toCertified charged) hV G ι src dst R cap τ P (fun k => (hs k).1) (fun k => (hs k).2) N hN
      walk hcap hR hsucc
  have h2 := zero_subset_vanishing G ι src dst cap
  have h3 := routing_subset_zero G ι src dst cap
  exact ⟨(h2.trans h1).antisymm h3, h1.antisymm (h3.trans h2)⟩

#print axioms charged
#print axioms success_bound_two
#print axioms success_bound_two_pairs
#print axioms two_le_of_successBound
#print axioms successBound_iff
#print axioms coding_eq_routing_nine
end NineSites.Replay.Sharp
