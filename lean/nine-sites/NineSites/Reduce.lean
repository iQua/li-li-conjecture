import NineSites.Signed
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-!
# Reductions of protocols

* `Protocol.map` pushes a protocol forward along a map of sites. It covers merging of sites at
  distance zero, relabeling, and adding idle sites.
* `Protocol.splitLinks` forwards every transmission along a prescribed path.
* `Protocol.extend` moves the ends of every request outwards along a geodesic.
-/
namespace NineSites
open Finset

structure Semimetric {V : Type} (d : V → V → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

theorem Semimetric.nonneg {V : Type} {d : V → V → ℝ} (h : Semimetric d) (x y : V) :
    0 ≤ d x y := by
  have := h.tri x y x
  rw [h.self, h.symm y x] at this
  linarith

/-- The price inequality for `d` and every zero-error protocol on `V`. -/
def PriceOK {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ) : Prop :=
  ∀ (I τ : Type) [Fintype I] [Fintype τ] [LinearOrder τ] (P : Protocol V I τ), P.PriceIneq d

section Map
variable {V V' I τ : Type} [LinearOrder τ]

/-- Relabel, merge or embed the sites of a protocol. -/
def Protocol.map (P : Protocol V I τ) (π : V → V') : Protocol V' I τ where
  src i := π (P.src i)
  dst i := π (P.dst i)
  Msg := P.Msg
  tail t := π (P.tail t)
  head t := π (P.head t)
  Sym := P.Sym
  enc := P.enc
  causal t ω ν hm hu := P.causal t ω ν (fun i hi => hm i (by rw [hi]))
    (fun u h1 h2 => hu u h1 (by rw [h2]))
  decode i ω ν hm hu := P.decode i ω ν (fun j hj => hm j (by rw [hj]))
    (fun u h => hu u (by rw [h]))

open Classical in
theorem Protocol.map_h [Fintype I] [Fintype τ] (P : Protocol V I τ) (π : V → V') (A : Finset I)
    (T : Finset τ) : (P.map π).h A T = P.h A T := by
  have e : (P.map π).obs = P.obs := by funext x; cases x <;> rfl
  exact congrArg (fun o => (uniformLaw P.Inputs).shannon o (A.disjSum T)) e

theorem Protocol.map_q [Fintype I] [Fintype τ] (P : Protocol V I τ) (π : V → V') (t : τ)
    (A : Finset I) (T : Finset τ) : (P.map π).q t A T = P.q t A T := by
  unfold Protocol.q
  rw [P.map_h π, P.map_h π]

theorem PriceOK.comap [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {d : V' → V' → ℝ} (h : PriceOK d) (π : V → V') : PriceOK (fun x y => d (π x) (π y)) := by
  intro I τ _ _ _ P
  exact h I τ (P.map π)

end Map

section Split
variable {V I τ : Type} [LinearOrder τ]

/-- Transmissions from a site to itself never help. -/
theorem Protocol.site_replay [Finite τ] (P : Protocol V I τ) (v : V) (ω ν : ∀ i, P.Msg i)
    (hm : ∀ i, P.src i = v → ω i = ν i) (good : τ → Prop)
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
def Protocol.splitLinks [Finite τ] (P : Protocol V I τ) (n : τ → ℕ) (p : τ → ℕ → V)
    (h0 : ∀ t, p t 0 = P.tail t) (h1 : ∀ t, p t (n t) = P.head t) :
    Protocol V I (Σₗ t, Fin (n t)) where
  src := P.src
  dst := P.dst
  Msg := P.Msg
  tail a := p (ofLex a).1 (ofLex a).2
  head a := p (ofLex a).1 ((ofLex a).2 + 1)
  Sym a := P.Sym (ofLex a).1
  enc a := P.enc (ofLex a).1
  causal := by
    intro a ω ν hm hu
    obtain ⟨t, i, hi⟩ := a
    change P.enc t ω = P.enc t ν
    change ∀ j, P.src j = p t i → ω j = ν j at hm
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
def Protocol.extend [LinearOrder I] (P : Protocol V I τ) (s t : I → V) :
    Protocol V I (I ⊕ₗ (τ ⊕ₗ I)) where
  src := s
  dst := t
  Msg := P.Msg
  tail a := Sum.elim s (fun b => Sum.elim P.tail P.dst (ofLex b)) (ofLex a)
  head a := Sum.elim P.src (fun b => Sum.elim P.head t (ofLex b)) (ofLex a)
  Sym a := Sum.elim P.Msg (fun b => Sum.elim P.Sym P.Msg (ofLex b)) (ofLex a)
  symFintype a := by
    rcases a with i | t | i
    · exact P.msgFintype i
    · exact P.symFintype t
    · exact P.msgFintype i
  enc a ω := match a with
    | .inl i => ω i
    | .inr (.inl t) => P.enc t ω
    | .inr (.inr i) => ω i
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

section Geodesics
variable {V : Type}

/-- `xy` is not the long side of a tight triangle. -/
def Primitive (d : V → V → ℝ) (x y : V) : Prop :=
  x ≠ y ∧ ∀ k, k ≠ x → k ≠ y → d x y < d x k + d k y

/-- `xy` is not a short side of a tight triangle. -/
def Maximal' (d : V → V → ℝ) (x y : V) : Prop :=
  x ≠ y ∧ ∀ k, k ≠ x → k ≠ y → d x k < d x y + d y k ∧ d y k < d x y + d x k

/-- Every pair is joined by a shortest path of primitive links. -/
theorem exists_primitive_path [Finite V] {d : V → V → ℝ} (hd : Semimetric d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (x y : V) :
    ∃ (n : ℕ) (p : ℕ → V), p 0 = x ∧ p n = y ∧ (∀ i < n, Primitive d (p i) (p (i + 1))) ∧
      ∑ i ∈ range n, d (p i) (p (i + 1)) = d x y := by
  classical
  haveI := Fintype.ofFinite V
  generalize hN : (univ.filter fun q : V × V => d q.1 q.2 < d x y).card = N
  induction N using Nat.strong_induction_on generalizing x y with
  | _ N ih =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, fun _ => x, rfl, rfl, by simp, by simp [hd.self]⟩
    by_cases hp : Primitive d x y
    · refine ⟨1, fun i => if i = 0 then x else y, by simp, by simp, ?_, by simp⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using hp
    · unfold Primitive at hp
      push_neg at hp
      obtain ⟨k, hkx, hky, hk⟩ := hp hxy
      have he : d x y = d x k + d k y := le_antisymm (hd.tri x k y) hk
      have h1 := hpos x k (Ne.symm hkx)
      have h2 := hpos k y hky
      have card_lt : ∀ a b, d a b < d x y →
          (univ.filter fun q : V × V => d q.1 q.2 < d a b).card < N := by
        intro a b hab
        rw [← hN]
        refine card_lt_card ⟨fun q hq => ?_, fun h => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hq ⊢
          exact hq.trans hab
        · have := h (show (a, b) ∈ _ by simpa using hab)
          simp at this
      obtain ⟨n₁, p₁, a1, a2, a3, a4⟩ := ih _ (card_lt x k (by linarith)) x k rfl
      obtain ⟨n₂, p₂, b1, b2, b3, b4⟩ := ih _ (card_lt k y (by linarith)) k y rfl
      have key1 : ∀ i, i ≤ n₁ → (fun i => if i ≤ n₁ then p₁ i else p₂ (i - n₁)) i = p₁ i :=
        fun i hi => by simp [hi]
      have key2 : ∀ i, (fun i => if i ≤ n₁ then p₁ i else p₂ (i - n₁)) (n₁ + i) = p₂ i := by
        intro i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [a2, b1]
        · simp [show ¬ (n₁ + i ≤ n₁) by omega]
      refine ⟨n₁ + n₂, fun i => if i ≤ n₁ then p₁ i else p₂ (i - n₁), ?_, ?_, ?_, ?_⟩
      · rw [key1 0 (Nat.zero_le _), a1]
      · rw [key2, b2]
      · intro i hi
        rcases lt_or_ge i n₁ with h | h
        · rw [key1 i h.le, key1 (i + 1) h]
          exact a3 i h
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [key2, add_assoc, key2]
          exact b3 j (by omega)
      · rw [sum_range_add, he, ← a4, ← b4]
        congr 1
        · refine sum_congr rfl fun i hi => ?_
          have := mem_range.1 hi
          rw [key1 i this.le, key1 (i + 1) this]
        · refine sum_congr rfl fun i _ => ?_
          rw [key2, add_assoc, key2]

/-- Every pair extends along a geodesic to a maximal pair. -/
theorem exists_maximal_pair [Finite V] {d : V → V → ℝ} (hd : Semimetric d)
    (hpos : ∀ x y, x ≠ y → 0 < d x y) (x y : V) :
    ∃ a b, d a b = d a x + d x y + d y b ∧ (a = b ∨ Maximal' d a b) := by
  classical
  haveI := Fintype.ofFinite V
  by_cases hxy : x = y
  · subst hxy
    exact ⟨x, x, by simp [hd.self], Or.inl rfl⟩
  let G := univ.filter fun q : V × V => d q.1 q.2 = d q.1 x + d x y + d y q.2
  have hG : G.Nonempty := ⟨(x, y), by simp [G, hd.self]⟩
  obtain ⟨⟨a, b⟩, hm, hmax⟩ := G.exists_max_image (fun q => d q.1 q.2) hG
  have hab : d a b = d a x + d x y + d y b := by simpa [G] using hm
  refine ⟨a, b, hab, Or.inr ⟨?_, ?_⟩⟩
  · rintro rfl
    have := hpos x y hxy
    have h1 := hd.nonneg a x
    have h2 := hd.nonneg y a
    rw [hd.self] at hab
    linarith
  · intro k hka hkb
    constructor
    · by_contra hn
      push_neg at hn
      have h1 := hd.tri y b k
      have h2 := hd.tri a x k
      have h3 := hd.tri x y k
      have h4 : d a k = d a x + d x y + d y k := by linarith
      have h5 := hmax (a, k) (by simpa [G] using h4)
      have h6 := hpos b k (Ne.symm hkb)
      simp only at h5
      linarith
    · by_contra hn
      push_neg at hn
      have h1 := hd.tri k a x
      have h2 := hd.tri k x b
      have h3 := hd.tri x y b
      have s1 := hd.symm k a
      have s2 := hd.symm k b
      have h4 : d k b = d k x + d x y + d y b := by linarith
      have h5 := hmax (k, b) (by simpa [G] using h4)
      have h6 := hpos a k (Ne.symm hka)
      simp only at h5
      linarith

end Geodesics

/-- **Reduction.** For a positive semimetric it suffices to treat primitive links and maximal
requests. -/
theorem priceOK_of_reduced {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (H : ∀ (I τ : Type) [Fintype I] [Fintype τ] [LinearOrder τ] (P : Protocol V I τ),
      (∀ t, Primitive d (P.tail t) (P.head t)) →
      (∀ i, P.src i = P.dst i ∨ Maximal' d (P.src i) (P.dst i)) → P.PriceIneq d) :
    PriceOK d := by
  intro I τ _ _ _ P
  classical
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  choose a b hab hmax using fun i => exists_maximal_pair hd hpos (P.src i) (P.dst i)
  let Q := P.extend a b
  choose n p p0 p1 pp ps using fun t => exists_primitive_path hd hpos (Q.tail t) (Q.head t)
  let R := Q.splitLinks n p p0 p1
  have hR : R.PriceIneq d := H I _ R (fun t => pp _ _ (ofLex t).2.2) hmax
  have hQ : Q.PriceIneq d := by
    unfold Protocol.PriceIneq at hR ⊢
    refine hR.trans (le_of_eq ?_)
    rw [← Equiv.sum_comp toLex, Fintype.sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    rw [← ps t, sum_mul, ← Fin.sum_univ_eq_sum_range (fun i => d (p t i) (p t (i + 1)) * Q.cost t)]
    rfl
  unfold Protocol.PriceIneq at hQ ⊢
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
    (∑ t, d (P.tail t) (P.head t) * P.cost t + ∑ i, d (P.dst i) (b i) * P.rate i) at hQ
  linarith

/-- The signed cut certificate, for all protocols. -/
theorem priceOK_of_signed {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ] {d : V → V → ℝ}
    (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (S : κ → Finset V) (lam : κ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcover : ∀ s t, Maximal' d s t → a * d s t ≤ ∑ k, if sep (S k) s t then lam k else 0)
    (hpay : ∀ x y, Primitive d x y → Pays (Maximal' d) S lam (a * d x y) x y) :
    PriceOK d :=
  priceOK_of_reduced hd hpos fun _ _ _ _ _ P hL hD =>
    signed_price P d hd.self (Primitive d) (Maximal' d) (fun t => Or.inr (hL t)) hD S lam a ha hcover hpay

end NineSites
