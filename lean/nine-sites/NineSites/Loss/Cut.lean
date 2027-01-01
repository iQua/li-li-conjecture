import NineSites.Loss.Noisy

set_option autoImplicit false

/-!
# Replay and the cut identities, with losses

A side of a cut is a `Finset V`. The outside of a side, together with the symbols
crossing it, can replay every transmission that touches the outside.
-/
namespace NineSites
open Finset
namespace Noisy
variable {V I τ : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype τ] [LinearOrder τ]
  (P : Noisy V I τ)

/-- `t` has exactly one endpoint in `W`. -/
def Crosses (W : Finset V) (t : τ) : Prop := ¬(P.tail t ∈ W ↔ P.head t ∈ W)

instance (W : Finset V) : DecidablePred (P.Crosses W) := fun _ => inferInstanceAs (Decidable (¬ _))

/-- All transmissions crossing `W`. -/
def cut (W : Finset V) : Finset τ := univ.filter (P.Crosses W)

/-- Transmissions leaving `W`. -/
def out (W : Finset V) : Finset τ := univ.filter fun t => P.tail t ∈ W ∧ P.head t ∉ W

/-- Messages originating outside `W`. -/
def outsideMsgs (W : Finset V) : Finset I := univ.filter fun i => P.src i ∉ W

/-- Messages leaving `W`. -/
def leaving (W : Finset V) : Finset I := univ.filter fun i => P.src i ∈ W ∧ P.dst i ∉ W

/-- **Replay.** Suppose two inputs agree on the messages originating outside `W` and on every
symbol before time `t` that crosses `W`. Then they agree on every symbol before `t` that has an
endpoint outside `W`, and also on symbol `t` when its sender is outside `W`. -/
theorem replay (W : Finset V) (ω ν : P.Ω) (good : τ → Prop)
    (hgood : ∀ u v, good v → u < v → good u)
    (hm : ∀ i, P.src i ∉ W → P.msg i ω = P.msg i ν)
    (hc : ∀ u, good u → P.Crosses W u → P.enc u ω = P.enc u ν) :
    ∀ u, (good u ∨ (∀ v, v < u → good v) ∧ P.tail u ∉ W) → (P.tail u ∉ W ∨ P.head u ∉ W) →
      P.enc u ω = P.enc u ν := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro hu ht
    by_cases hs : P.tail u ∈ W
    · rcases hu with hu | hu
      · exact hc u hu (by
          unfold Crosses
          have : P.head u ∉ W := ht.resolve_left (fun h => h hs)
          tauto)
      · exact absurd hs hu.2
    · have hbelow : ∀ v, v < u → good v := by
        rcases hu with hu | hu
        · exact fun v hv => hgood v u hu hv
        · exact hu.1
      refine P.causal u ω ν (fun i hi => hm i (by rwa [hi])) (fun v hv hh => ?_)
      exact ih v hv (Or.inl (hbelow v hv)) (Or.inr (by rwa [hh]))

/-- Innovation of `t` across `W` when the messages in `K` are known. -/
noncomputable def qcut (t : τ) (W : Finset V) (K : Finset I) : ℝ :=
  P.q t K ((P.cut W).filter (· < t))

theorem qcut_nonneg (t : τ) (W : Finset V) (K : Finset I) : 0 ≤ P.qcut t W K := P.q_nonneg _ _ _
theorem qcut_le_cost (t : τ) (W : Finset V) (K : Finset I) : P.qcut t W K ≤ P.cost t :=
  P.q_le_cost _ _ _

/-- **Prefix order.** -/
theorem qcut_mono (t : τ) {W U : Finset V} {K L : Finset I} (hWU : W ⊆ U)
    (hK : P.outsideMsgs W ⊆ K) (hLK : L ⊆ K) : P.qcut t W K ≤ P.qcut t U L := by
  have e := P.q_det t (K := K) (T := (P.cut W).filter (· < t)) (T' := (P.cut U).filter (· < t))
    (fun ω ν H => ⟨by simp, fun u hu => by
      simp only [mem_filter, cut, mem_univ, true_and] at hu
      refine P.replay W ω ν (· < t) (fun a b hb hab => hab.trans hb)
        (fun i hi => H.1 i (hK (by simp [outsideMsgs, hi])))
        (fun v hv hcv => H.2 v (by simp [cut, hcv, hv])) u (Or.inl hu.2) ?_
      by_contra hn
      push_neg at hn
      exact hu.1 (iff_of_true (hWU hn.1) (hWU hn.2))⟩)
  unfold qcut
  rw [← e]
  exact P.q_antitone t hLK (subset_union_right)

/-- The outward innovations add up to the conditional entropy of the cut transcript. -/
theorem sum_qcut (W : Finset V) {K : Finset I} (hK : P.outsideMsgs W ⊆ K) :
    ∑ t ∈ P.out W, P.qcut t W K = P.h K (P.cut W) - P.h K ∅ := by
  rw [P.chain K (P.cut W)]
  symm
  have hsub : P.out W ⊆ P.cut W := by
    intro t ht
    simp only [out, mem_filter, mem_univ, true_and] at ht
    simp only [cut, mem_filter, mem_univ, true_and, Crosses]
    tauto
  refine (sum_subset hsub (fun t ht hnt => ?_)).symm
  refine P.q_eq_zero t (fun ω ν H => ?_)
  have hs : P.tail t ∉ W := by
    simp only [cut, mem_filter, mem_univ, true_and, Crosses] at ht
    simp only [out, mem_filter, mem_univ, true_and] at hnt
    tauto
  refine P.replay W ω ν (· < t) (fun a b hb hab => hab.trans hb)
    (fun i hi => H.1 i (hK (by simp [outsideMsgs, hi])))
    (fun v hv hcv => H.2 v (by simp [cut, hcv, hv])) t (Or.inr ⟨fun v hv => hv, hs⟩) (Or.inl hs)

open Classical in
/-- The outside decodes every message leaving `W`. -/
theorem decode_cut (W : Finset V) {K : Finset I} (hK : P.outsideMsgs W ⊆ K) :
    P.h (K ∪ P.leaving W) (P.cut W) = P.h K (P.cut W) := by
  classical
  have := P.h_det (A := K) (A' := P.leaving W) (T := P.cut W) (T' := ∅)
    (fun ω ν H => ⟨fun i hi => ?_, by simp⟩)
  · simpa using this
  · simp only [leaving, mem_filter, mem_univ, true_and] at hi
    have hm : ∀ j, P.src j ∉ W → P.msg j ω = P.msg j ν := fun j hj => H.1 j (hK (by simp [outsideMsgs, hj]))
    refine P.decode i ω ν (fun j hj => hm j (by rw [hj]; exact hi.2)) (fun u hu => ?_)
    exact P.replay W ω ν (fun _ => True) (fun _ _ _ _ => trivial) hm
      (fun v _ hcv => H.2 v (by simpa [cut] using hcv)) u (Or.inl trivial)
      (Or.inr (by rw [hu]; exact hi.2))

/-- Messages known in the minus state: everything except requests internal to `W`. -/
def knownMinus (W : Finset V) : Finset I :=
  univ.filter fun i => ¬(P.src i ∈ W ∧ P.dst i ∈ W)

open Classical in
theorem knownMinus_eq (W : Finset V) : P.knownMinus W = P.outsideMsgs W ∪ P.leaving W := by
  ext i
  simp only [knownMinus, outsideMsgs, leaving, mem_filter, mem_univ, true_and, mem_union]
  tauto

/-- **Equation (5), with a loss.** The two states of a side pay for the requests leaving it. -/
theorem two_states (W : Finset V) :
    ∑ i ∈ P.leaving W, P.rate i - P.loss ≤
      ∑ t ∈ P.out W, (P.qcut t W (P.outsideMsgs W) - P.qcut t W (P.knownMinus W)) ∧
    ∑ t ∈ P.out W, (P.qcut t W (P.outsideMsgs W) - P.qcut t W (P.knownMinus W)) ≤
      ∑ i ∈ P.leaving W, P.rate i := by
  classical
  have hd : Disjoint (P.outsideMsgs W) (P.leaving W) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [outsideMsgs, leaving, mem_filter, mem_univ, true_and] at hi hi'
    exact hi hi'.1
  rw [sum_sub_distrib, P.sum_qcut W subset_rfl,
    P.sum_qcut W (K := P.knownMinus W) (by rw [P.knownMinus_eq]; exact subset_union_left),
    P.knownMinus_eq, P.decode_cut W subset_rfl]
  have h1 := P.h_add (P.outsideMsgs W) (P.leaving W)
  have h2 := P.h_add_ge _ _ hd
  constructor <;> linarith

end Noisy
end NineSites
