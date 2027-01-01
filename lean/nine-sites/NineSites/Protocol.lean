import Entropy.ShannonSubmodularity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Basic

set_option autoImplicit false

/-!
# Fixed-schedule protocols and their transcripts

`Protocol V I τ` is a zero-error multiple-unicast protocol on a site set `V`.
`I` indexes independent uniform messages and the finite linear order `τ` indexes
the prescribed transmissions. Coding is arbitrary: a transmitted symbol may be
any function of the sender's own messages and the symbols it received earlier.
This is stated semantically (`causal`), so it covers nonlinear and interactive
codes. `decode` is exact recovery at the destination.

`h A T` is the Shannon entropy (in nats, for the uniform law on the messages) of
the messages in `A` together with the symbols in `T`.
-/
namespace NineSites
open Finset NonlinearStar

structure Protocol (V I τ : Type) [LinearOrder τ] where
  src : I → V
  dst : I → V
  Msg : I → Type
  [msgFintype : ∀ i, Fintype (Msg i)]
  [msgNonempty : ∀ i, Nonempty (Msg i)]
  tail : τ → V
  head : τ → V
  Sym : τ → Type
  [symFintype : ∀ t, Fintype (Sym t)]
  enc : ∀ t, (∀ i, Msg i) → Sym t
  causal : ∀ t ω ν, (∀ i, src i = tail t → ω i = ν i) →
    (∀ u, u < t → head u = tail t → enc u ω = enc u ν) → enc t ω = enc t ν
  decode : ∀ i ω ν, (∀ j, src j = dst i → ω j = ν j) →
    (∀ u, head u = dst i → enc u ω = enc u ν) → ω i = ν i

attribute [instance] Protocol.msgFintype Protocol.msgNonempty Protocol.symFintype

/-- The uniform law on a finite nonempty type. -/
noncomputable def uniformLaw (Ω : Type) [Fintype Ω] [Nonempty Ω] : FiniteLaw Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

namespace Protocol
variable {V I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ] (P : Protocol V I τ)

/-- Joint message space. -/
abbrev Inputs : Type := ∀ i, P.Msg i

/-- The rate of message `i`, in nats. -/
noncomputable def rate (i : I) : ℝ := Real.log (Fintype.card (P.Msg i))

/-- The budget of transmission `t`, in nats. -/
noncomputable def cost (t : τ) : ℝ := Real.log (Fintype.card (P.Sym t))

theorem rate_nonneg (i : I) : 0 ≤ P.rate i := Real.log_natCast_nonneg _
theorem cost_nonneg (t : τ) : 0 ≤ P.cost t := Real.log_natCast_nonneg _

/-- All observable variables, with values in one common type. -/
def obs : I ⊕ τ → P.Inputs → (Σ i, P.Msg i) ⊕ (Σ t, P.Sym t)
  | .inl i, ω => .inl ⟨i, ω i⟩
  | .inr t, ω => .inr ⟨t, P.enc t ω⟩

open Classical in
/-- Entropy of the messages in `A` and the symbols in `T`. -/
noncomputable def h (A : Finset I) (T : Finset τ) : ℝ :=
  (uniformLaw P.Inputs).shannon P.obs (A.disjSum T)

/-- Two inputs look the same through `A` and `T`. -/
def Same (A : Finset I) (T : Finset τ) (ω ν : P.Inputs) : Prop :=
  (∀ i ∈ A, ω i = ν i) ∧ ∀ t ∈ T, P.enc t ω = P.enc t ν

theorem agree_iff (A : Finset I) (T : Finset τ) (ω ν : P.Inputs) :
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
  have := (uniformLaw P.Inputs).shannon_submod P.obs (A.disjSum T) (A'.disjSum T')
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
  have := (uniformLaw P.Inputs).shannon_union_of_functionOf P.obs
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

end Protocol
end NineSites
