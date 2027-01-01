import NineSites.Protocol

set_option autoImplicit false

/-!
# Protocols that are run on a set of inputs

`Noisy V I τ` is a fixed-schedule protocol together with a set `Ω` of joint inputs on which every
message is recovered. For a protocol with errors `Ω` is the set of inputs that are decoded
correctly. The messages are uniform on `Ω`. They need not be independent, and `loss` is the number
of nats that is missing: the total rate minus the logarithm of the size of `Ω`. For joint
success probability `p` it is `log (1 / p)`.
-/
namespace NineSites
open Finset NonlinearStar

structure Noisy (V I τ : Type) [LinearOrder τ] where
  src : I → V
  dst : I → V
  Msg : I → Type
  [msgFintype : ∀ i, Fintype (Msg i)]
  tail : τ → V
  head : τ → V
  Sym : τ → Type
  [symFintype : ∀ t, Fintype (Sym t)]
  Ω : Type
  [inputs : Fintype Ω]
  [nonempty : Nonempty Ω]
  msg : ∀ i, Ω → Msg i
  inj : ∀ ω ν, (∀ i, msg i ω = msg i ν) → ω = ν
  enc : ∀ t, Ω → Sym t
  causal : ∀ t ω ν, (∀ i, src i = tail t → msg i ω = msg i ν) →
    (∀ u, u < t → head u = tail t → enc u ω = enc u ν) → enc t ω = enc t ν
  decode : ∀ i ω ν, (∀ j, src j = dst i → msg j ω = msg j ν) →
    (∀ u, head u = dst i → enc u ω = enc u ν) → msg i ω = msg i ν

attribute [instance] Noisy.msgFintype Noisy.symFintype Noisy.inputs Noisy.nonempty

namespace Noisy
variable {V I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy V I τ)

/-- The rate of message `i`, in nats. -/
noncomputable def rate (i : I) : ℝ := Real.log (Fintype.card (P.Msg i))

/-- The budget of transmission `t`, in nats. -/
noncomputable def cost (t : τ) : ℝ := Real.log (Fintype.card (P.Sym t))

/-- The missing number of nats. -/
noncomputable def loss : ℝ := ∑ i, P.rate i - Real.log (Fintype.card P.Ω)

theorem rate_nonneg (i : I) : 0 ≤ P.rate i := Real.log_natCast_nonneg _
theorem cost_nonneg (t : τ) : 0 ≤ P.cost t := Real.log_natCast_nonneg _

/-- All observable variables, with values in one common type. -/
def obs : I ⊕ τ → P.Ω → (Σ i, P.Msg i) ⊕ (Σ t, P.Sym t)
  | .inl i, ω => .inl ⟨i, P.msg i ω⟩
  | .inr t, ω => .inr ⟨t, P.enc t ω⟩

open Classical in
/-- Entropy of the messages in `A` and the symbols in `T`. -/
noncomputable def h (A : Finset I) (T : Finset τ) : ℝ :=
  (uniformLaw P.Ω).shannon P.obs (A.disjSum T)

/-- Two inputs look the same through `A` and `T`. -/
def Same (A : Finset I) (T : Finset τ) (ω ν : P.Ω) : Prop :=
  (∀ i ∈ A, P.msg i ω = P.msg i ν) ∧ ∀ t ∈ T, P.enc t ω = P.enc t ν

theorem agree_iff (A : Finset I) (T : Finset τ) (ω ν : P.Ω) :
    FiniteLaw.Agree P.obs (A.disjSum T) ω ν ↔ P.Same A T ω ν := by
  constructor
  · intro H
    refine ⟨fun i hi => ?_, fun t ht => ?_⟩
    · have := H (.inl i) (by simpa using hi)
      simpa [obs] using this
    · have := H (.inr t) (by simpa using ht)
      simpa [obs] using this
  · rintro ⟨H1, H2⟩ (i | t) hx
    · simp [obs, H1 i (by simpa using hx)]
    · simp [obs, H2 t (by simpa using hx)]

open Classical in
theorem h_mono {A A' : Finset I} {T T' : Finset τ} (hA : A ⊆ A') (hT : T ⊆ T') :
    P.h A T ≤ P.h A' T' :=
  FiniteLaw.shannon_mono _ _ (Finset.disjSum_mono hA hT)

open Classical in
theorem h_submod (A A' : Finset I) (T T' : Finset τ) :
    P.h (A ∪ A') (T ∪ T') + P.h (A ∩ A') (T ∩ T') ≤ P.h A T + P.h A' T' := by
  have := (uniformLaw P.Ω).shannon_submod P.obs (A.disjSum T) (A'.disjSum T')
  have e1 : A.disjSum T ∪ A'.disjSum T' = (A ∪ A').disjSum (T ∪ T') := by
    ext (x | x) <;> simp
  have e2 : A.disjSum T ∩ A'.disjSum T' = (A ∩ A').disjSum (T ∩ T') := by
    ext (x | x) <;> simp
  rw [e1, e2] at this
  exact this

@[simp] theorem h_empty : P.h ∅ ∅ = 0 := by
  classical
  have : (∅ : Finset I).disjSum (∅ : Finset τ) = ∅ := by simp
  simp [h, this]

open Classical in
/-- Determined observations add no entropy. -/
theorem h_det {A A' : Finset I} {T T' : Finset τ}
    (H : ∀ ω ν, P.Same A T ω ν → P.Same A' T' ω ν) :
    P.h (A ∪ A') (T ∪ T') = P.h A T := by
  have := (uniformLaw P.Ω).shannon_union_of_functionOf P.obs
    (M := A'.disjSum T') (A := A.disjSum T) (fun ω ν hh =>
      (P.agree_iff _ _ _ _).2 (H _ _ ((P.agree_iff _ _ _ _).1 hh)))
  have e : A'.disjSum T' ∪ A.disjSum T = (A ∪ A').disjSum (T ∪ T') := by
    ext (x | x) <;> simp [or_comm]
  rw [e] at this
  exact this

/-- Mutually determining observations have equal entropy. -/
theorem h_congr {A A' : Finset I} {T T' : Finset τ}
    (H : ∀ ω ν, P.Same A T ω ν ↔ P.Same A' T' ω ν) : P.h A T = P.h A' T' := by
  classical
  rw [← P.h_det (fun ω ν => (H ω ν).1), union_comm A, union_comm T,
    P.h_det (fun ω ν => (H ω ν).2)]

/-- Innovation of `t` given known messages `K` and symbols `T`. -/
noncomputable def q (t : τ) (K : Finset I) (T : Finset τ) : ℝ :=
  P.h K (insert t T) - P.h K T

theorem q_nonneg (t : τ) (K : Finset I) (T : Finset τ) : 0 ≤ P.q t K T :=
  sub_nonneg.2 (P.h_mono subset_rfl (subset_insert _ _))

/-- Conditioning on more observations lowers the innovation. -/
theorem q_antitone (t : τ) {K L : Finset I} {T S : Finset τ} (hK : L ⊆ K) (hT : S ⊆ T) :
    P.q t K T ≤ P.q t L S := by
  classical
  have h1 := P.h_submod K L T (insert t S)
  have h2 : K ∪ L = K := union_eq_left.2 hK
  have h3 : T ∪ insert t S = insert t T := by
    rw [union_insert, union_eq_left.2 hT]
  have h4 : P.h L S ≤ P.h (K ∩ L) (T ∩ insert t S) :=
    P.h_mono (subset_inter hK subset_rfl) (subset_inter hT (subset_insert _ _))
  rw [h2, h3] at h1
  unfold q
  linarith

/-- Adding determined conditioning does not change an innovation. -/
theorem q_det (t : τ) {K : Finset I} {T T' : Finset τ}
    (H : ∀ ω ν, P.Same K T ω ν → P.Same ∅ T' ω ν) :
    P.q t K (T ∪ T') = P.q t K T := by
  classical
  have e1 := P.h_det (A := K) (A' := ∅) (T := T) (T' := T') H
  have e2 := P.h_det (A := K) (A' := ∅) (T := insert t T) (T' := T')
    (fun ω ν hh => H ω ν ⟨hh.1, fun u hu => hh.2 u (mem_insert_of_mem hu)⟩)
  simp only [union_empty, insert_union] at e1 e2
  unfold q
  rw [e1, e2]

/-- A symbol determined by the conditioning has zero innovation. -/
theorem q_eq_zero (t : τ) {K : Finset I} {T : Finset τ}
    (H : ∀ ω ν, P.Same K T ω ν → P.enc t ω = P.enc t ν) : P.q t K T = 0 := by
  classical
  have e := P.h_det (A := K) (A' := ∅) (T := T) (T' := {t})
    (fun ω ν hh => ⟨by simp, by simpa using H ω ν hh⟩)
  have : T ∪ {t} = insert t T := by rw [union_comm, ← insert_eq]
  rw [union_empty, this] at e
  unfold q
  rw [e, sub_self]

/-- The chain rule along the schedule. -/
theorem chain (K : Finset I) (S : Finset τ) :
    P.h K S - P.h K ∅ = ∑ t ∈ S, P.q t K (S.filter (· < t)) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [sum_insert hna]
    have e1 : (insert a s).filter (· < a) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hx
      · exact fun hx => ⟨Or.inr hx, ha x hx⟩
    have e2 : ∀ t ∈ s, (insert a s).filter (· < t) = s.filter (· < t) := by
      intro t ht
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd (hlt.trans (ha t ht)) (lt_irrefl _)
        · exact ⟨hx, hlt⟩
      · exact fun hx => ⟨Or.inr hx.1, hx.2⟩
    rw [e1, sum_congr rfl (fun t ht => by rw [e2 t ht]), ← ih]
    unfold q
    ring

section Values

/-- A finite-valued observation has entropy at most the log of its alphabet size. -/
theorem h_bound {α : Type} [Fintype α] (f : P.Ω → α) (A : Finset I) (T : Finset τ)
    (hf : ∀ ω ν, P.Same A T ω ν ↔ f ω = f ν) : P.h A T ≤ Real.log (Fintype.card α) := by
  classical
  haveI : Nonempty α := ⟨f (Classical.choice P.nonempty)⟩
  let U := uniformLaw P.Ω
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hcell : ∀ ω, U.pushMass f (f ω) = U.cellMass P.obs (A.disjSum T) ω := by
    intro ω
    refine U.pushMass_eq_cellMass P.obs f _ ω (fun ν => ?_)
    rw [P.agree_iff]
    exact (hf _ _).symm
  have hg := finite_gibbs (fun a : α => U.pushMass f a)
    (fun _ => (Fintype.card α : ℝ)⁻¹)
    (fun a => U.pushMass_nonneg _ a) (fun _ => by positivity) (fun _ _ => by positivity)
    (by rw [U.pushMass_total]; simp [hN.ne'])
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, U.pushMass_total, one_mul, Real.log_inv] at hg
  rw [U.pushforward_sum f (fun a => Real.log (U.pushMass f a))] at hg
  simp only [hcell] at hg
  unfold h FiniteLaw.shannon
  simp only [U] at hg
  linarith

theorem h_single (t : τ) : P.h ∅ {t} ≤ P.cost t :=
  P.h_bound (P.enc t) ∅ {t} fun ω ν => by simp [Same]

/-- Every innovation is bounded by the budget of its transmission. -/
theorem q_le_cost (t : τ) (K : Finset I) (T : Finset τ) : P.q t K T ≤ P.cost t := by
  refine (P.q_antitone t (empty_subset K) (empty_subset T)).trans ?_
  have := P.h_single t
  unfold q
  rw [P.h_empty, sub_zero]
  simpa using this

open Classical in
/-- The entropy of messages is at most the sum of their rates, relative to known messages. -/
theorem h_add (A B : Finset I) : P.h (A ∪ B) ∅ ≤ P.h A ∅ + ∑ i ∈ B, P.rate i := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih =>
    have h1 := P.h_submod (A ∪ B) {i} ∅ ∅
    have h2 : P.h {i} ∅ ≤ P.rate i := P.h_bound (P.msg i) {i} ∅ fun ω ν => by simp [Same]
    have h3 : 0 ≤ P.h ((A ∪ B) ∩ {i}) (∅ ∩ ∅) := by
      have := P.h_mono (empty_subset ((A ∪ B) ∩ {i})) (empty_subset (∅ ∩ ∅ : Finset τ))
      rwa [P.h_empty] at this
    rw [sum_insert hi, show A ∪ insert i B = A ∪ B ∪ {i} by ext x; simp]
    simp only [union_empty] at h1
    linarith

/-- All messages together have full entropy on `Ω`. -/
theorem h_all : P.h univ ∅ = ∑ i, P.rate i - P.loss := by
  classical
  have hcell : ∀ ω, (uniformLaw P.Ω).cellMass P.obs ((univ : Finset I).disjSum (∅ : Finset τ)) ω =
      (Fintype.card P.Ω : ℝ)⁻¹ := by
    intro ω
    have e : FiniteLaw.cell P.obs ((univ : Finset I).disjSum (∅ : Finset τ)) ω = {ω} := by
      ext ν
      rw [FiniteLaw.mem_cell, P.agree_iff, mem_singleton]
      constructor
      · exact fun H => P.inj _ _ fun i => H.1 i (mem_univ i)
      · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    unfold FiniteLaw.cellMass
    rw [e, sum_singleton]
    rfl
  unfold loss h FiniteLaw.shannon
  rw [sum_congr rfl (fun ω _ => by rw [hcell ω]), ← sum_mul, FiniteLaw.total, one_mul, Real.log_inv]
  ring

theorem h_msgs_le (A : Finset I) : P.h A ∅ ≤ ∑ i ∈ A, P.rate i := by
  classical
  have := P.h_add ∅ A
  rwa [empty_union, P.h_empty, zero_add] at this

open Classical in
/-- Adding messages to known ones adds nearly their rates. -/
theorem h_add_ge (A B : Finset I) (hd : Disjoint A B) :
    P.h A ∅ + ∑ i ∈ B, P.rate i - P.loss ≤ P.h (A ∪ B) ∅ := by
  have h1 := P.h_add (A ∪ B) (A ∪ B)ᶜ
  rw [union_compl, P.h_all] at h1
  have h2 := P.h_msgs_le A
  have h3 := sum_add_sum_compl (A ∪ B) P.rate
  rw [sum_union hd] at h3
  linarith

theorem loss_nonneg : 0 ≤ P.loss := by
  have h1 := P.h_msgs_le univ
  rw [P.h_all] at h1
  linarith

end Values

end Noisy
end NineSites
