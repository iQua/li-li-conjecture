import NineSites.Protocol

set_option autoImplicit false

/-! # Independence of the messages and the alphabet bound -/
namespace NineSites
open Finset NonlinearStar
namespace Protocol
variable {V I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ] (P : Protocol V I τ)

open Classical in
/-- Messages are independent and uniform, so their joint entropy is the sum of the rates. -/
theorem h_msgs (A : Finset I) : P.h A ∅ = ∑ i ∈ A, P.rate i := by
  have hcard : ∀ ω : P.Inputs,
      (univ.filter (fun ν : P.Inputs => ∀ i ∈ A, ν i = ω i)).card =
        ∏ i, (if i ∈ A then 1 else Fintype.card (P.Msg i)) := by
    intro ω
    have e : univ.filter (fun ν : P.Inputs => ∀ i ∈ A, ν i = ω i) =
        Fintype.piFinset (fun i => if i ∈ A then ({ω i} : Finset (P.Msg i)) else univ) := by
      ext ν
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro H i
        by_cases hi : i ∈ A
        · simp [hi, H i hi]
        · simp [hi]
      · intro H i hi
        simpa [hi] using H i
    rw [e, Fintype.card_piFinset]
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hN : (Fintype.card P.Inputs : ℝ) = ∏ i, (Fintype.card (P.Msg i) : ℝ) := by
    have : Fintype.card P.Inputs = ∏ i, Fintype.card (P.Msg i) := Fintype.card_pi
    rw [this]; push_cast; rfl
  have hpos : ∀ i, (0 : ℝ) < Fintype.card (P.Msg i) := fun i => by
    exact_mod_cast Fintype.card_pos
  have hmass : ∀ ω : P.Inputs,
      (uniformLaw P.Inputs).cellMass P.obs (A.disjSum ∅) ω = ∏ i ∈ A, (Fintype.card (P.Msg i) : ℝ)⁻¹ := by
    intro ω
    have e : FiniteLaw.cell P.obs (A.disjSum (∅ : Finset τ)) ω =
        univ.filter (fun ν : P.Inputs => ∀ i ∈ A, ν i = ω i) := by
      ext ν
      rw [FiniteLaw.mem_cell, P.agree_iff]
      simp [Same]
    unfold FiniteLaw.cellMass
    rw [e]
    simp only [uniformLaw, sum_const, nsmul_eq_mul]
    rw [hcard ω, hN]
    push_cast
    rw [← prod_mul_prod_compl A (fun i => (Fintype.card (P.Msg i) : ℝ)),
      ← prod_mul_prod_compl A (fun i => (if i ∈ A then (1 : ℝ) else Fintype.card (P.Msg i))),
      prod_congr rfl (fun i hi => by rw [if_pos hi] :
        ∀ i ∈ A, (if i ∈ A then (1 : ℝ) else Fintype.card (P.Msg i)) = 1),
      prod_congr rfl (fun i hi => by rw [if_neg (mem_compl.1 hi)] :
        ∀ i ∈ Aᶜ, (if i ∈ A then (1 : ℝ) else Fintype.card (P.Msg i)) = Fintype.card (P.Msg i))]
    have hc : (∏ i ∈ Aᶜ, (Fintype.card (P.Msg i) : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => (hpos i).ne'
    rw [prod_const_one, one_mul, mul_inv, prod_inv_distrib, mul_comm (∏ i ∈ A, _)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  unfold h FiniteLaw.shannon
  rw [sum_congr rfl (fun ω _ => by rw [hmass ω]), ← sum_mul, FiniteLaw.total, one_mul,
    Real.log_prod (fun i _ => (inv_pos.2 (hpos i)).ne'), ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [Real.log_inv, neg_neg]; rfl

/-- A finite-valued observation has entropy at most the log of its alphabet size. -/
theorem h_single (t : τ) : P.h ∅ {t} ≤ P.cost t := by
  classical
  haveI : Nonempty (P.Sym t) := ⟨P.enc t (fun i => Classical.choice (P.msgNonempty i))⟩
  let U := uniformLaw P.Inputs
  have hN : (0 : ℝ) < Fintype.card (P.Sym t) := by exact_mod_cast Fintype.card_pos
  have hcell : ∀ ω, U.pushMass (P.enc t) (P.enc t ω) = U.cellMass P.obs ((∅ : Finset I).disjSum {t}) ω := by
    intro ω
    refine U.pushMass_eq_cellMass P.obs (P.enc t) _ ω (fun ν => ?_)
    rw [P.agree_iff]
    simp [Same]
  have hg := finite_gibbs (fun a : P.Sym t => U.pushMass (P.enc t) a)
    (fun _ => (Fintype.card (P.Sym t) : ℝ)⁻¹)
    (fun a => U.pushMass_nonneg _ a) (fun _ => by positivity) (fun _ _ => by positivity)
    (by rw [U.pushMass_total]; simp [hN.ne'])
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, U.pushMass_total, one_mul, Real.log_inv] at hg
  rw [U.pushforward_sum (P.enc t) (fun a => Real.log (U.pushMass (P.enc t) a))] at hg
  simp only [hcell] at hg
  unfold h FiniteLaw.shannon cost
  simp only [U] at hg
  linarith

/-- Every innovation is bounded by the budget of its transmission. -/
theorem q_le_cost (t : τ) (K : Finset I) (T : Finset τ) : P.q t K T ≤ P.cost t := by
  refine (P.q_antitone t (empty_subset K) (empty_subset T)).trans ?_
  have := P.h_single t
  unfold q
  rw [P.h_empty, sub_zero]
  simpa using this

end Protocol
end NineSites
