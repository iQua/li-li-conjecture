import NineSites.Loss.Reduce

set_option autoImplicit false

/-! # Fixing some messages

Fix the messages outside `J` at the values that leave the largest set of inputs. The loss does not
increase. -/
namespace NineSites
open Finset
variable {V I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

/-- Keep only the messages in `J`. The set `Ω'` consists of inputs that agree outside `J`. -/
def Noisy.fix (P : Noisy V I τ) (J : I → Prop) (Ω' : Finset P.Ω) (hne : Ω'.Nonempty)
    (hfix : ∀ ω ∈ Ω', ∀ ν ∈ Ω', ∀ i, ¬ J i → P.msg i ω = P.msg i ν) :
    Noisy V {i // J i} τ where
  src i := P.src i.1
  dst i := P.dst i.1
  Msg i := P.Msg i.1
  tail := P.tail
  head := P.head
  Sym := P.Sym
  Ω := {ω // ω ∈ Ω'}
  nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  msg i ω := P.msg i.1 ω.1
  inj ω ν h := Subtype.ext (P.inj _ _ fun i => by
    by_cases hi : J i
    · exact h ⟨i, hi⟩
    · exact hfix _ ω.2 _ ν.2 i hi)
  enc t ω := P.enc t ω.1
  causal t ω ν hm hu := P.causal t ω.1 ν.1 (fun i hi => by
    by_cases h : J i
    · exact hm ⟨i, h⟩ hi
    · exact hfix _ ω.2 _ ν.2 i h) hu
  decode i ω ν hm hu := P.decode i.1 ω.1 ν.1 (fun j hj => by
    by_cases h : J j
    · exact hm ⟨j, h⟩ hj
    · exact hfix _ ω.2 _ ν.2 j h) hu

open Classical in
/-- There is a good choice of the fixed values. -/
theorem Noisy.exists_fix (P : Noisy V I τ) (J : I → Prop) :
    ∃ (Ω' : Finset P.Ω) (hne : Ω'.Nonempty)
      (hfix : ∀ ω ∈ Ω', ∀ ν ∈ Ω', ∀ i, ¬ J i → P.msg i ω = P.msg i ν),
      (P.fix J Ω' hne hfix).loss ≤ P.loss := by
  let F : P.Ω → (∀ i : {i // ¬ J i}, P.Msg i.1) := fun ω i => P.msg i.1 ω
  haveI : Nonempty (∀ i : {i // ¬ J i}, P.Msg i.1) := P.nonempty.map F
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => (univ.filter fun ω => F ω = a).card
  set Ω' := univ.filter fun ω => F ω = a with hΩ
  have hcount : Fintype.card P.Ω ≤ Fintype.card (∀ i : {i // ¬ J i}, P.Msg i.1) * Ω'.card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := F) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    refine (sum_le_sum fun b _ => ha b).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
  have h0 : 0 < Fintype.card P.Ω := Fintype.card_pos
  have hne : Ω'.Nonempty := by
    rw [← card_pos]
    by_contra h
    have : Ω'.card = 0 := by omega
    rw [this, mul_zero] at hcount
    omega
  have hfix : ∀ ω ∈ Ω', ∀ ν ∈ Ω', ∀ i, ¬ J i → P.msg i ω = P.msg i ν := by
    intro ω h1 ν h2 i hi
    have e1 := (mem_filter.1 h1).2
    have e2 := (mem_filter.1 h2).2
    exact congrFun (e1.trans e2.symm) ⟨i, hi⟩
  refine ⟨Ω', hne, hfix, ?_⟩
  have hc : (0 : ℝ) < Ω'.card := by exact_mod_cast card_pos.2 hne
  have hm : (0 : ℝ) < Fintype.card (∀ i : {i // ¬ J i}, P.Msg i.1) := by
    exact_mod_cast Fintype.card_pos
  have h1 : Real.log (Fintype.card P.Ω) ≤
      ∑ i : {i // ¬ J i}, P.rate i.1 + Real.log Ω'.card := by
    have h2 : (Fintype.card P.Ω : ℝ) ≤ Fintype.card (∀ i : {i // ¬ J i}, P.Msg i.1) * Ω'.card := by
      exact_mod_cast hcount
    have h3 := Real.log_le_log (by exact_mod_cast h0) h2
    rw [Real.log_mul hm.ne' hc.ne'] at h3
    have h4 : Real.log (Fintype.card (∀ i : {i // ¬ J i}, P.Msg i.1)) =
        ∑ i : {i // ¬ J i}, P.rate i.1 := by
      rw [Fintype.card_pi]
      push_cast
      rw [Real.log_prod]
      · rfl
      · intro i _
        have : Nonempty (P.Msg i.1) := P.nonempty.map (P.msg i.1)
        exact_mod_cast Fintype.card_ne_zero
    rwa [h4] at h3
  have h5 : ∑ i, P.rate i = ∑ i : {i // J i}, P.rate i.1 + ∑ i : {i // ¬ J i}, P.rate i.1 :=
    (Fintype.sum_subtype_add_sum_subtype J P.rate).symm
  have h6 : (P.fix J Ω' hne hfix).loss = ∑ i : {i // J i}, P.rate i.1 - Real.log Ω'.card := by
    have : Fintype.card {ω // ω ∈ Ω'} = Ω'.card := Fintype.card_coe Ω'
    unfold Noisy.loss
    rw [← this]
    rfl
  rw [h6]
  unfold Noisy.loss
  linarith

end NineSites
