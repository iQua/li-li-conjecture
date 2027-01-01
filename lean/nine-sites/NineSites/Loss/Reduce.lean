import NineSites.Reduce
import NineSites.Loss.Signed

set_option autoImplicit false

/-! # Reductions of protocols, with losses

The set of inputs and the loss do not change. -/
namespace NineSites
open Finset

/-- The price inequality for `d` and every protocol on `V`, with error `K * loss`. -/
def PriceLoss {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (K : ℝ) : Prop :=
  ∀ (I τ : Type) [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy V I τ), P.PriceIneq d K

section Map
variable {V V' I τ : Type} [LinearOrder τ]

/-- Relabel, merge or embed the sites of a protocol. -/
def Noisy.map (P : Noisy V I τ) (π : V → V') : Noisy V' I τ where
  src i := π (P.src i)
  dst i := π (P.dst i)
  Msg := P.Msg
  Ω := P.Ω
  msg := P.msg
  inj := P.inj
  tail t := π (P.tail t)
  head t := π (P.head t)
  Sym := P.Sym
  enc := P.enc
  causal t ω ν hm hu := P.causal t ω ν (fun i hi => hm i (by rw [hi]))
    (fun u h1 h2 => hu u h1 (by rw [h2]))
  decode i ω ν hm hu := P.decode i ω ν (fun j hj => hm j (by rw [hj]))
    (fun u h => hu u (by rw [h]))

open Classical in
theorem Noisy.map_h [Fintype I] [Fintype τ] (P : Noisy V I τ) (π : V → V') (A : Finset I)
    (T : Finset τ) : (P.map π).h A T = P.h A T := by
  have e : (P.map π).obs = P.obs := by funext x; cases x <;> rfl
  exact congrArg (fun o => (uniformLaw P.Ω).shannon o (A.disjSum T)) e

theorem Noisy.map_q [Fintype I] [Fintype τ] (P : Noisy V I τ) (π : V → V') (t : τ)
    (A : Finset I) (T : Finset τ) : (P.map π).q t A T = P.q t A T := by
  unfold Noisy.q
  rw [P.map_h π, P.map_h π]

theorem PriceLoss.comap [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {d : V' → V' → ℝ} {K : ℝ} (h : PriceLoss d K) (π : V → V') :
    PriceLoss (fun x y => d (π x) (π y)) K := by
  intro I τ _ _ _ P
  exact h I τ (P.map π)

end Map

section Split
variable {V I τ : Type} [LinearOrder τ]

/-- Transmissions from a site to itself never help. -/
theorem Noisy.site_replay [Finite τ] (P : Noisy V I τ) (v : V) (ω ν : P.Ω)
    (hm : ∀ i, P.src i = v → P.msg i ω = P.msg i ν) (good : τ → Prop)
    (hgood : ∀ u w, good w → u < w → good u)
    (hr : ∀ u, good u → P.head u = v → P.tail u ≠ v → P.enc u ω = P.enc u ν) :
    ∀ u, good u → P.head u = v → P.enc u ω = P.enc u ν := by
  intro u
  haveI : WellFoundedLT τ := Finite.to_wellFoundedLT
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro hu hh
    by_cases ht : P.tail u = v
    · exact P.causal u ω ν (fun i hi => hm i (hi.trans ht))
        (fun w hw hwh => ih w hw (hgood w u hu hw) (hwh.trans ht))
    · exact hr u hu hh ht

/-- Forward the symbol of every transmission `t` along the path `p t 0, …, p t (n t)`. -/
def Noisy.splitLinks [Finite τ] (P : Noisy V I τ) (n : τ → ℕ) (p : τ → ℕ → V)
    (h0 : ∀ t, p t 0 = P.tail t) (h1 : ∀ t, p t (n t) = P.head t) :
    Noisy V I (Σₗ t, Fin (n t)) where
  src := P.src
  dst := P.dst
  Msg := P.Msg
  Ω := P.Ω
  msg := P.msg
  inj := P.inj
  tail a := p (ofLex a).1 (ofLex a).2
  head a := p (ofLex a).1 ((ofLex a).2 + 1)
  Sym a := P.Sym (ofLex a).1
  enc a := P.enc (ofLex a).1
  causal := by
    intro a ω ν hm hu
    obtain ⟨t, i, hi⟩ := a
    change P.enc t ω = P.enc t ν
    change ∀ j, P.src j = p t i → P.msg j ω = P.msg j ν at hm
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [h0] at hm
      refine P.causal t ω ν hm (fun u hut hh => ?_)
      refine P.site_replay (P.tail t) ω ν hm (· < t) (fun a b hb hab => hab.trans hb)
        (fun w hw hwh hwt => ?_) u hut hh
      have hn : 0 < n w := by
        rcases Nat.eq_zero_or_pos (n w) with h | h
        · exact absurd (by rw [← h0 w, ← hwh, ← h1 w, h]) hwt
        · exact h
      refine hu (toLex ⟨w, n w - 1, by omega⟩) (Sigma.Lex.left _ _ hw) ?_
      change p w (n w - 1 + 1) = p t 0
      rw [Nat.sub_add_cancel hn, h1, h0, hwh]
    · refine hu (toLex ⟨t, i - 1, by omega⟩) (Sigma.Lex.right _ _ ?_) ?_
      · change i - 1 < i
        omega
      · change p t (i - 1 + 1) = p t i
        rw [Nat.sub_add_cancel h]
  decode := by
    intro i ω ν hm hu
    refine P.decode i ω ν hm (fun u hh => ?_)
    refine P.site_replay (P.dst i) ω ν hm (fun _ => True) (fun _ _ _ _ => trivial)
      (fun w _ hwh hwt => ?_) u trivial hh
    have hn : 0 < n w := by
      rcases Nat.eq_zero_or_pos (n w) with h | h
      · exact absurd (by rw [← h0 w, ← hwh, ← h1 w, h]) hwt
      · exact h
    refine hu (toLex ⟨w, n w - 1, by omega⟩) ?_
    change p w (n w - 1 + 1) = P.dst i
    rw [Nat.sub_add_cancel hn, h1, hwh]

/-- Send each message from a new source to its old source first, and from its old destination
to a new destination at the end. -/
def Noisy.extend [LinearOrder I] (P : Noisy V I τ) (s t : I → V) :
    Noisy V I (I ⊕ₗ (τ ⊕ₗ I)) where
  src := s
  dst := t
  Msg := P.Msg
  Ω := P.Ω
  msg := P.msg
  inj := P.inj
  tail a := Sum.elim s (fun b => Sum.elim P.tail P.dst (ofLex b)) (ofLex a)
  head a := Sum.elim P.src (fun b => Sum.elim P.head t (ofLex b)) (ofLex a)
  Sym a := Sum.elim P.Msg (fun b => Sum.elim P.Sym P.Msg (ofLex b)) (ofLex a)
  symFintype a := by
    rcases a with i | t | i
    · exact P.msgFintype i
    · exact P.symFintype t
    · exact P.msgFintype i
  enc a ω := match a with
    | .inl i => P.msg i ω
    | .inr (.inl t) => P.enc t ω
    | .inr (.inr i) => P.msg i ω
  causal := by
    intro a ω ν hm hu
    rcases a with i | u | i
    · exact hm i rfl
    · refine P.causal u ω ν (fun j hj => ?_) (fun w hw hh => ?_)
      · exact hu (toLex (.inl j)) (Sum.Lex.inl_lt_inr _ _) hj
      · exact hu (toLex (.inr (toLex (.inl w))))
          (Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inl_lt_inl_iff.2 hw)) hh
    · refine P.decode i ω ν (fun j hj => ?_) (fun w hh => ?_)
      · exact hu (toLex (.inl j)) (Sum.Lex.inl_lt_inr _ _) hj
      · exact hu (toLex (.inr (toLex (.inl w))))
          (Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inl_lt_inr _ _)) hh
  decode := by
    intro i ω ν _ hu
    exact hu (toLex (.inr (toLex (.inr i)))) rfl

end Split

/-- **Reduction.** For a positive semimetric it suffices to treat primitive links and maximal
requests. -/
theorem priceLoss_of_reduced {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} {K : ℝ}
    (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (H : ∀ (I τ : Type) [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy V I τ),
      (∀ t, Primitive d (P.tail t) (P.head t)) →
      (∀ i, P.src i = P.dst i ∨ Maximal' d (P.src i) (P.dst i)) → P.PriceIneq d K) :
    PriceLoss d K := by
  intro I τ _ _ _ P
  classical
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  choose a b hab hmax using fun i => exists_maximal_pair hd hpos (P.src i) (P.dst i)
  let Q := P.extend a b
  choose n p p0 p1 pp ps using fun t => exists_primitive_path hd hpos (Q.tail t) (Q.head t)
  let R := Q.splitLinks n p p0 p1
  have hR : R.PriceIneq d K := H I _ R (fun t => pp _ _ (ofLex t).2.2) hmax
  have hQ : Q.PriceIneq d K := by
    unfold Noisy.PriceIneq at hR ⊢
    refine hR.trans (le_of_eq (congrArg (· + K * P.loss) ?_))
    rw [← Equiv.sum_comp toLex, Fintype.sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    rw [← ps t, sum_mul, ← Fin.sum_univ_eq_sum_range (fun i => d (p t i) (p t (i + 1)) * Q.cost t)]
    rfl
  unfold Noisy.PriceIneq at hQ ⊢
  rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type, ← Equiv.sum_comp toLex (fun x => _),
    Fintype.sum_sum_type] at hQ
  have e1 : ∀ i, d (a i) (b i) * P.rate i = d (a i) (P.src i) * P.rate i +
      d (P.src i) (P.dst i) * P.rate i + d (P.dst i) (b i) * P.rate i := fun i => by
    rw [hab i]; ring
  have e2 : ∑ i, d (Q.src i) (Q.dst i) * Q.rate i = ∑ i, d (a i) (P.src i) * P.rate i +
      ∑ i, d (P.src i) (P.dst i) * P.rate i + ∑ i, d (P.dst i) (b i) * P.rate i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => e1 i
  rw [e2] at hQ
  change _ ≤ ∑ i, d (a i) (P.src i) * P.rate i +
    (∑ t, d (P.tail t) (P.head t) * P.cost t + ∑ i, d (P.dst i) (b i) * P.rate i) + K * P.loss at hQ
  linarith

/-- The signed cut certificate, for all protocols. -/
theorem priceLoss_of_signed {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ] {d : V → V → ℝ}
    (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (S : κ → Finset V) (lam : κ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcover : ∀ s t, Maximal' d s t → a * d s t ≤ ∑ k, if sep (S k) s t then lam k else 0)
    (hpay : ∀ x y, Primitive d x y → Pays (Maximal' d) S lam (a * d x y) x y) :
    PriceLoss d (2 * (∑ k, |lam k|) / a) :=
  priceLoss_of_reduced hd hpos fun _ _ _ _ _ P hL hD =>
    signed_price_loss P d hd.self (Primitive d) (Maximal' d) (fun t => Or.inr (hL t)) hD S lam a ha hcover hpay

end NineSites
