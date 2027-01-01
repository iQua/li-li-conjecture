import NineSites.Loss.Routing

set_option autoImplicit false

/-!
# Codes with errors

`Scheme V I τ` is a randomized fixed-schedule protocol that may make errors. The seed is known to
all sites, which includes private randomness. `success` is the probability that all messages are
recovered.

* `success_bound` is the success bound with some constant `C`, without a value for it. The bound in
  `Loss/Strong.lean` has the constant two for each pair of sites.
* `routable_of_limit` gives the rates in the limit when the logarithm of the inverse success
  probability is small compared to the blocklength.
* `routable_of_vanishing` is the case of vanishing error.
-/
namespace NineSites
open Finset Filter

structure Scheme (V I τ : Type) [LinearOrder τ] where
  src : I → V
  dst : I → V
  Msg : I → Type
  [msgFintype : ∀ i, Fintype (Msg i)]
  [msgNonempty : ∀ i, Nonempty (Msg i)]
  tail : τ → V
  head : τ → V
  Sym : τ → Type
  [symFintype : ∀ t, Fintype (Sym t)]
  Seed : Type
  [seedFintype : Fintype Seed]
  prob : Seed → ℝ
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_sum : ∑ s, prob s = 1
  enc : Seed → ∀ t, (∀ i, Msg i) → Sym t
  causal : ∀ s t ω ν, (∀ i, src i = tail t → ω i = ν i) →
    (∀ u, u < t → head u = tail t → enc s u ω = enc s u ν) → enc s t ω = enc s t ν
  guess : Seed → ∀ i, (∀ i, Msg i) → Msg i
  view : ∀ s i ω ν, (∀ j, src j = dst i → ω j = ν j) →
    (∀ u, head u = dst i → enc s u ω = enc s u ν) → guess s i ω = guess s i ν

attribute [instance] Scheme.msgFintype Scheme.msgNonempty Scheme.symFintype Scheme.seedFintype

namespace Scheme
variable {V I τ : Type} [Fintype I] [LinearOrder τ] (P : Scheme V I τ)

/-- The rate of message `i`, in nats. -/
noncomputable def rate (i : I) : ℝ := Real.log (Fintype.card (P.Msg i))

/-- The budget of transmission `t`, in nats. -/
noncomputable def cost (t : τ) : ℝ := Real.log (Fintype.card (P.Sym t))

open Classical in
/-- The inputs that are recovered by all destinations for the seed `s`. -/
noncomputable def good (s : P.Seed) : Finset (∀ i, P.Msg i) :=
  univ.filter fun ω => ∀ i, P.guess s i ω = ω i

theorem mem_good {s : P.Seed} {ω : ∀ i, P.Msg i} : ω ∈ P.good s ↔ ∀ i, P.guess s i ω = ω i := by
  classical
  simp [good]

open Classical in
/-- The probability that every message is recovered, for independent uniform messages. -/
noncomputable def success : ℝ :=
  ∑ s, P.prob s * ((P.good s).card / Fintype.card (∀ i, P.Msg i))

/-- The protocol for one seed on the inputs that are decoded correctly. -/
noncomputable def run (s : P.Seed) (hne : (P.good s).Nonempty) : Noisy V I τ where
  src := P.src
  dst := P.dst
  Msg := P.Msg
  tail := P.tail
  head := P.head
  Sym := P.Sym
  Ω := {ω // ω ∈ P.good s}
  nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  msg i ω := ω.1 i
  inj ω ν h := Subtype.ext (funext h)
  enc t ω := P.enc s t ω.1
  causal t ω ν := P.causal s t ω.1 ν.1
  decode i ω ν hm hu := by
    have h := P.view s i ω.1 ν.1 hm hu
    rwa [P.mem_good.1 ω.2 i, P.mem_good.1 ν.2 i] at h

theorem exists_seed (h : 0 < P.success) :
    ∃ (s : P.Seed) (hne : (P.good s).Nonempty), (P.run s hne).loss ≤ Real.log (1 / P.success) := by
  classical
  have hN : (0 : ℝ) < Fintype.card (∀ i, P.Msg i) := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, hs⟩ : ∃ s, P.success ≤ (P.good s).card / Fintype.card (∀ i, P.Msg i) := by
    by_contra hn
    push Not at hn
    have h1 : ∑ s, P.prob s * (P.success - (P.good s).card / Fintype.card (∀ i, P.Msg i)) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, P.prob_sum, one_mul]
      unfold success
      simp
    have h2 := (sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (P.prob_nonneg s) (sub_pos.2 (hn s)).le).1 h1
    have h3 : ∑ s, P.prob s = 0 := sum_eq_zero fun s hs =>
      (mul_eq_zero.1 (h2 s hs)).resolve_right (sub_pos.2 (hn s)).ne'
    rw [P.prob_sum] at h3
    exact one_ne_zero h3
  have hc : (0 : ℝ) < (P.good s).card := by
    by_contra hn
    have : ((P.good s).card : ℝ) = 0 := le_antisymm (not_lt.1 hn) (Nat.cast_nonneg _)
    rw [this, zero_div] at hs
    linarith
  have hne : (P.good s).Nonempty := card_pos.1 (by exact_mod_cast hc)
  refine ⟨s, hne, ?_⟩
  have h1 : (P.run s hne).loss =
      ∑ i, P.rate i - Real.log (P.good s).card := by
    have : Fintype.card {ω // ω ∈ P.good s} = (P.good s).card := Fintype.card_coe _
    unfold Noisy.loss
    rw [← this]
    rfl
  have h2 : Real.log (Fintype.card (∀ i, P.Msg i)) = ∑ i, P.rate i := by
    rw [Fintype.card_pi]
    push_cast
    rw [Real.log_prod]
    · rfl
    · intro i _
      exact_mod_cast Fintype.card_ne_zero
  rw [h1, ← h2, ← Real.log_div hN.ne' hc.ne']
  refine Real.log_le_log (div_pos hN hc) ?_
  rw [div_le_div_iff₀ hc h, one_mul]
  exact (le_div_iff₀' hN).1 hs

end Scheme

variable {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I]

/-- Lower rates are priced as well. -/
theorem Priced.mono {G : SimpleGraph U} {ι : V → U} {src dst : I → V} {a a' : I → ℝ}
    {cap : Sym2 U → ℝ} (h : Priced G ι src dst a cap) (ha : ∀ i, a' i ≤ a i) :
    Priced G ι src dst a' cap := fun w hw d hd hdq =>
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hd.nonneg _ _)).trans (h w hw d hd hdq)

open Classical in
/-- The inequalities behind the success bound. -/
theorem Scheme.priced [Fintype τ] [LinearOrder τ] {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ d : V → V → ℝ, Semimetric d → SoftPrice d C)
    (P : Scheme V I τ) (hP : 0 < P.success) (G : SimpleGraph U) (ι : V → U)
    (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t))) (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) :
    Priced G ι P.src P.dst (fun i => max (P.rate i - C * Real.log (1 / P.success)) 0) cap := by
  obtain ⟨s, hne, hl⟩ := P.exists_seed hP
  refine (priced_of_soft hs (P.run s hne) G ι walk cap hcap).mono fun i => ?_
  refine max_le_max ?_ le_rfl
  have := mul_le_mul_of_nonneg_left hl hC
  change P.rate i - _ ≤ P.rate i - _
  linarith

open Classical in
/-- **Success bound** (with an unspecified constant). There is a constant
`C` such that every randomized protocol with at most nine coding sites and success probability
`p > 0` satisfies: when each rate `r` is replaced by `max (r - C * log (1 / p)) 0`, the rates are
fractionally routable within the same capacities. -/
theorem success_bound (hcomplete : Completeness Certified) :
    ∃ C, 0 ≤ C ∧ ∀ {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ],
      Fintype.card V ≤ 9 → ∀ (P : Scheme V I τ), 0 < P.success →
      ∀ (G : SimpleGraph U) (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t)))
        (cap : Sym2 U → ℝ), (∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) →
        Routable G ι P.src P.dst (fun i => max (P.rate i - C * Real.log (1 / P.success)) 0) cap := by
  obtain ⟨C, hC, h⟩ := exists_constant hcomplete
  exact ⟨C, hC, fun hV P hP G ι walk cap hcap => routable_of_priced G ι _ _ _
    (fun _ => le_max_right _ _) cap (P.priced hC (h hV) hP G ι walk cap hcap)⟩

open Classical in
/-- **Limits of rates.** Take protocols for the same demands with blocklengths `N n > 0`. Suppose
the load on every edge is at most `N n * cap e`, the rates per unit of blocklength tend to `R`, and
`log (1 / success)` is small compared to the blocklength. Then `R` is fractionally routable. -/
theorem routable_of_limit (hcomplete : Completeness Certified) (hV : Fintype.card V ≤ 9)
    (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (R : I → ℝ) (cap : Sym2 U → ℝ)
    (τ : ℕ → Type) [∀ n, Fintype (τ n)] [∀ n, LinearOrder (τ n)] (P : ∀ n, Scheme V I (τ n))
    (hsrc : ∀ n, (P n).src = src) (hdst : ∀ n, (P n).dst = dst)
    (N : ℕ → ℝ) (hN : ∀ n, 0 < N n)
    (walk : ∀ n t, G.Walk (ι ((P n).tail t)) (ι ((P n).head t)))
    (hcap : ∀ n e, ∑ t, ((walk n t).edges.count e : ℝ) * (P n).cost t ≤ N n * cap e)
    (hR : ∀ i, Tendsto (fun n => (P n).rate i / N n) atTop (nhds (R i)))
    (hpos : ∀ᶠ n in atTop, 0 < (P n).success)
    (hloss : Tendsto (fun n => Real.log (1 / (P n).success) / N n) atTop (nhds 0)) :
    Routable G ι src dst R cap := by
  obtain ⟨C, hC, h⟩ := exists_constant hcomplete
  have hR0 : ∀ i, 0 ≤ R i := fun i => ge_of_tendsto' (hR i) fun n =>
    div_nonneg (Real.log_natCast_nonneg _) (hN n).le
  refine routable_of_priced G ι src dst R hR0 cap ?_
  intro w hw d hd hdq
  have hlim : Tendsto (fun n => ∑ i, d (src i) (dst i) *
      max ((P n).rate i / N n - C * (Real.log (1 / (P n).success) / N n)) 0) atTop
      (nhds (∑ i, d (src i) (dst i) * R i)) := by
    refine tendsto_finset_sum _ fun i _ => Tendsto.const_mul _ ?_
    have h1 := ((hR i).sub (hloss.const_mul C)).max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [mul_zero, sub_zero, max_eq_left (hR0 i)] at h1
  refine le_of_tendsto hlim (hpos.mono fun n hn => ?_)
  have h1 := (P n).priced hC (h hV) hn G ι (walk n) (fun e => N n * cap e) (hcap n) w hw d hd hdq
  rw [hsrc, hdst] at h1
  have h2 : ∑ i, d (src i) (dst i) *
      max ((P n).rate i / N n - C * (Real.log (1 / (P n).success) / N n)) 0 =
      (∑ i, d (src i) (dst i) * max ((P n).rate i - C * Real.log (1 / (P n).success)) 0) / N n := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc, ← max_div_div_right (hN n).le, zero_div, sub_div, mul_div_assoc C]
  have h3 : ∑ e, w e * (N n * cap e) = N n * ∑ e, w e * cap e := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  rw [h2, div_le_iff₀ (hN n), mul_comm _ (N n), ← h3]
  exact h1

open Classical in
/-- **Vanishing error.** The blocklengths are at least
one and the success probability tends to one. -/
theorem routable_of_vanishing (hcomplete : Completeness Certified) (hV : Fintype.card V ≤ 9)
    (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (R : I → ℝ) (cap : Sym2 U → ℝ)
    (τ : ℕ → Type) [∀ n, Fintype (τ n)] [∀ n, LinearOrder (τ n)] (P : ∀ n, Scheme V I (τ n))
    (hsrc : ∀ n, (P n).src = src) (hdst : ∀ n, (P n).dst = dst)
    (N : ℕ → ℝ) (hN : ∀ n, 1 ≤ N n)
    (walk : ∀ n t, G.Walk (ι ((P n).tail t)) (ι ((P n).head t)))
    (hcap : ∀ n e, ∑ t, ((walk n t).edges.count e : ℝ) * (P n).cost t ≤ N n * cap e)
    (hR : ∀ i, Tendsto (fun n => (P n).rate i / N n) atTop (nhds (R i)))
    (hs : Tendsto (fun n => (P n).success) atTop (nhds 1)) :
    Routable G ι src dst R cap := by
  refine routable_of_limit hcomplete hV G ι src dst R cap τ P hsrc hdst N
    (fun n => one_pos.trans_le (hN n)) walk hcap hR (hs.eventually (lt_mem_nhds one_pos)) ?_
  have h1 : Tendsto (fun n => Real.log (1 / (P n).success)) atTop (nhds 0) := by
    have := (hs.log one_ne_zero).neg
    simpa [Real.log_one, one_div, Real.log_inv] using this
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h1)
  rw [norm_div]
  refine div_le_self (norm_nonneg _) ?_
  rw [Real.norm_eq_abs]
  exact (hN n).trans (le_abs_self _)

end NineSites
