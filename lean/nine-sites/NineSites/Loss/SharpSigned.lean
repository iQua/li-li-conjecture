import NineSites.Loss.Prices
import NineSites.Loss.ChargeChecker

set_option autoImplicit false

/-!
# The charge of a signed certificate

In a signed family of cuts only the positive weights cost something when the success probability is
below one. A cut of weight `λ > 0` costs `2 * λ` times the loss, one for each of its two sides.
-/
namespace NineSites
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {κ : Type} [Fintype κ]
variable {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

/-- **The charge of a signed family.** The two states of a side pay at most for the requests that
leave it. The error therefore comes only from the cuts of positive weight. -/
theorem signed_price_charge (P : Noisy V I τ) (d : V → V → ℝ) (hd0 : ∀ x, d x x = 0)
    (L D : V → V → Prop)
    (hL : ∀ t, P.tail t = P.head t ∨ L (P.tail t) (P.head t))
    (hD : ∀ i, P.src i = P.dst i ∨ D (P.src i) (P.dst i))
    (S : κ → Finset V) (lam : κ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcover : ∀ s t, D s t → a * d s t ≤ ∑ k, if sep (S k) s t then lam k else 0)
    (hpay : ∀ x y, L x y → Pays D S lam (a * d x y) x y) :
    P.PriceIneq d (2 * (∑ k, max (lam k) 0) / a) := by
  -- one transmission
  have h1 : ∀ t, ∑ k, (if sep (S k) (P.tail t) (P.head t) then
      lam k * (P.stateFn t (side (S k) (P.tail t), true) -
        P.stateFn t (side (S k) (P.tail t), false)) else 0) ≤
      a * d (P.tail t) (P.head t) * P.cost t := by
    intro t
    rcases hL t with h | h
    · rw [h, hd0]
      simp [sep]
    · refine hpay _ _ h (P.cost t) (P.stateFn t) (P.cost_nonneg t) ?_ ?_
      · rintro ⟨W, b⟩ _ _
        cases b
        · exact ⟨P.qcut_nonneg _ _ _, P.qcut_le_cost _ _ _⟩
        · exact ⟨P.qcut_nonneg _ _ _, P.qcut_le_cost _ _ _⟩
      · exact fun s u _ _ hsu => P.stateFn_mono D hD t s u hsu
  -- one cut, both sides
  have h2 : ∀ W : Finset V, ∑ i, (if sep W (P.src i) (P.dst i) then P.rate i else 0) - 2 * P.loss ≤
      ∑ t, (if sep W (P.tail t) (P.head t) then
        (P.stateFn t (side W (P.tail t), true) - P.stateFn t (side W (P.tail t), false)) else 0) ∧
      ∑ t, (if sep W (P.tail t) (P.head t) then
        (P.stateFn t (side W (P.tail t), true) - P.stateFn t (side W (P.tail t), false)) else 0) ≤
      ∑ i, (if sep W (P.src i) (P.dst i) then P.rate i else 0) := by
    intro W
    have e1 := P.two_states W
    have e2 := P.two_states Wᶜ
    simp only [Noisy.out, Noisy.leaving, sum_filter] at e1 e2
    have e3 := add_le_add e1.1 e2.1
    have e4 := add_le_add e1.2 e2.2
    have f1 : ∑ t, (if sep W (P.tail t) (P.head t) then
        (P.stateFn t (side W (P.tail t), true) - P.stateFn t (side W (P.tail t), false)) else 0) =
        ∑ t, (if P.tail t ∈ W ∧ P.head t ∉ W then
          P.qcut t W (P.outsideMsgs W) - P.qcut t W (P.knownMinus W) else 0) +
        ∑ t, (if P.tail t ∈ Wᶜ ∧ P.head t ∉ Wᶜ then
          P.qcut t Wᶜ (P.outsideMsgs Wᶜ) - P.qcut t Wᶜ (P.knownMinus Wᶜ) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases h1 : P.tail t ∈ W <;> by_cases h2 : P.head t ∈ W <;>
        simp [sep, side, h1, h2, Noisy.stateFn]
    have f2 : ∑ i, (if sep W (P.src i) (P.dst i) then P.rate i else 0) =
        ∑ i, (if P.src i ∈ W ∧ P.dst i ∉ W then P.rate i else 0) +
        ∑ i, (if P.src i ∈ Wᶜ ∧ P.dst i ∉ Wᶜ then P.rate i else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h1 : P.src i ∈ W <;> by_cases h2 : P.dst i ∈ W <;> simp [sep, h1, h2]
    rw [f1, f2]
    constructor <;> linarith
  -- sum over transmissions
  have h3 := sum_le_sum fun t (_ : t ∈ (univ : Finset τ)) => h1 t
  rw [sum_comm] at h3
  have h4 : ∀ k, ∑ i, (if sep (S k) (P.src i) (P.dst i) then lam k else 0) * P.rate i -
      max (lam k) 0 * (2 * P.loss) ≤ ∑ t, (if sep (S k) (P.tail t) (P.head t) then
      lam k * (P.stateFn t (side (S k) (P.tail t), true) -
        P.stateFn t (side (S k) (P.tail t), false)) else 0) := by
    intro k
    set X := ∑ t, (if sep (S k) (P.tail t) (P.head t) then
      (P.stateFn t (side (S k) (P.tail t), true) - P.stateFn t (side (S k) (P.tail t), false)) else 0)
      with hX
    set Y := ∑ i, (if sep (S k) (P.src i) (P.dst i) then P.rate i else 0) with hY
    have e1 : ∑ i, (if sep (S k) (P.src i) (P.dst i) then lam k else 0) * P.rate i = lam k * Y := by
      rw [hY, mul_sum]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    have e2 : ∑ t, (if sep (S k) (P.tail t) (P.head t) then
        lam k * (P.stateFn t (side (S k) (P.tail t), true) -
          P.stateFn t (side (S k) (P.tail t), false)) else 0) = lam k * X := by
      rw [hX, mul_sum]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [e1, e2]
    have h := h2 (S k)
    rw [← hX, ← hY] at h
    have hl := P.loss_nonneg
    rcases le_total 0 (lam k) with h0 | h0
    · rw [max_eq_left h0]
      nlinarith [mul_le_mul_of_nonneg_left h.1 h0]
    · rw [max_eq_right h0]
      nlinarith [mul_le_mul_of_nonpos_left h.2 h0]
  have h7 := (sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => h4 k).trans h3
  rw [sum_sub_distrib, sum_comm, ← sum_mul (f := fun k => max (lam k) 0)] at h7
  have h5 : ∀ i, a * d (P.src i) (P.dst i) * P.rate i ≤
      ∑ k, (if sep (S k) (P.src i) (P.dst i) then lam k else 0) * P.rate i := by
    intro i
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (P.rate_nonneg i)
    rcases hD i with h | h
    · rw [h, hd0]; simp [sep]
    · exact hcover _ _ h
  have h6 := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => h5 i
  unfold Noisy.PriceIneq
  have e1 : ∑ i, a * d (P.src i) (P.dst i) * P.rate i =
      a * ∑ i, d (P.src i) (P.dst i) * P.rate i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ t, a * d (P.tail t) (P.head t) * P.cost t =
      a * ∑ t, d (P.tail t) (P.head t) * P.cost t := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1] at h6
  rw [e2] at h7
  refine le_of_mul_le_mul_left ?_ ha
  have e3 : a * (∑ t, d (P.tail t) (P.head t) * P.cost t + 2 * (∑ k, max (lam k) 0) / a * P.loss) =
      a * ∑ t, d (P.tail t) (P.head t) * P.cost t + (∑ k, max (lam k) 0) * (2 * P.loss) := by
    field_simp
  rw [e3]
  linarith


/-- The signed cut certificate with its charge, for all protocols. -/
theorem priceLoss_of_signed_charge {d : V → V → ℝ}
    (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (S : κ → Finset V) (lam : κ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcover : ∀ s t, Maximal' d s t → a * d s t ≤ ∑ k, if sep (S k) s t then lam k else 0)
    (hpay : ∀ x y, Primitive d x y → Pays (Maximal' d) S lam (a * d x y) x y) :
    PriceLoss d (2 * (∑ k, max (lam k) 0) / a) :=
  priceLoss_of_reduced hd hpos fun _ _ _ _ _ P hL hD =>
    signed_price_charge P d hd.self (Primitive d) (Maximal' d) (fun t => Or.inr (hL t)) hD S lam a ha
      hcover hpay

/-- Twice the total length of the maximal pairs: every pair is counted in both orders. -/
noncomputable def total {W : Type} [Fintype W] (d : W → W → ℝ) : ℝ := by
  classical exact ∑ x, ∑ y, if Maximal' d x y then d x y else 0

/-- Two sites: the cut separating them, whose charge is twice the distance. -/
theorem priceLoss_two_total (hc : Fintype.card V = 2)
    {d : V → V → ℝ} (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y) :
    PriceLoss d (total d) := by
  obtain ⟨u, v, huv, huniv⟩ := card_eq_two.1 (by rwa [card_univ] : (univ : Finset V).card = 2)
  have hcase : ∀ x, x = u ∨ x = v := fun x => by
    have := mem_univ x
    rw [huniv] at this
    simpa using this
  have hsep : ∀ x y, x ≠ y → sep ({u} : Finset V) x y ∧ d x y = d u v := by
    intro x y hne
    rcases hcase x with rfl | rfl <;> rcases hcase y with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨by simp [sep, huv.symm], rfl⟩
    · exact ⟨by simp [sep, huv.symm], hd.symm _ _⟩
    · exact absurd rfl hne
  have hmax : ∀ x y, x ≠ y → Maximal' d x y := fun x y hne => ⟨hne, fun k hx hy => by
    rcases hcase x with rfl | rfl <;> rcases hcase y with rfl | rfl <;>
      rcases hcase k with rfl | rfl <;> simp_all⟩
  have key := priceLoss_of_signed_charge (κ := Unit) hd hpos (fun _ => {u}) (fun _ => d u v) 1
    one_pos ?_ ?_
  · refine key.mono (le_of_eq ?_)
    unfold total
    rw [huniv, sum_pair huv, sum_pair huv, sum_pair huv, if_neg fun h => h.1 rfl,
      if_pos (hmax _ _ huv), if_pos (hmax _ _ huv.symm), if_neg fun h => h.1 rfl, hd.symm v u]
    simp only [univ_unique, sum_const, card_singleton, one_smul, max_eq_left (hpos u v huv).le]
    ring
  · intro s t h
    simp [(hsep s t h.1).1, (hsep s t h.1).2]
  · intro x y h B f hB hf _
    obtain ⟨h1, h2⟩ := hsep x y h.1
    have hx : x ∈ side ({u} : Finset V) x := by unfold side; split_ifs with hx <;> simp_all
    have hy : y ∉ side ({u} : Finset V) x := by
      unfold side
      unfold sep at h1
      split_ifs with hx
      · tauto
      · simp only [mem_compl]; tauto
    have a1 := hf (side {u} x, true) hx hy
    have a2 := hf (side {u} x, false) hx hy
    simp only [univ_unique, sum_const, card_singleton, one_smul, if_pos h1, h2, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [a1.2, a2.1]) (hpos u v huv).le

namespace Checker

theorem posWeight_cast : ∀ cuts : List (Nat × Int),
    ((posWeight cuts : ℕ) : ℝ) = (cuts.map fun c => max ((c.2 : Int) : ℝ) 0).sum
  | [] => by simp [posWeight]
  | c :: cuts => by
    have ih := posWeight_cast cuts
    simp only [posWeight, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, Nat.cast_add]
    congr 1
    rw [← Int.cast_natCast, Int.toNat_eq_max]
    push_cast
    rfl

/-- **Signed certificates**, with the charge. -/
theorem check_charge {flow : Flow} {D : Table} {c : Cert} (h : checkWith flow D c = true) :
    PriceLoss (dist D) (((2 * posWeight c.cuts : ℕ) : ℝ) / c.scale) := by
  unfold checkWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, all9_iff, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hmet, hscale⟩, hcov⟩, hpay⟩ := h
  obtain ⟨hd, hpos⟩ := isMetric_sound hmet
  have key := priceLoss_of_signed_charge hd hpos (cutSet c.cuts) (cutWt c.cuts) c.scale
    (by exact_mod_cast hscale) ?_ ?_
  · rwa [show 2 * (∑ k, max (cutWt c.cuts k) 0) = ((2 * posWeight c.cuts : ℕ) : ℝ) by
      push_cast
      rw [posWeight_cast, ← sum_fin_get c.cuts (fun c => max ((c.2 : Int) : ℝ) 0)]
      rfl] at key
  · intro s t hst
    have h1 := (hcov s t).resolve_left (by simp [isMax_of hst])
    have h2 : ((c.scale * D.at s t : ℕ) : ℝ) ≤ ((cover c.cuts s t : Int) : ℝ) := by
      exact_mod_cast h1
    rw [cover_cast, ← sum_fin_get c.cuts (fun c => if sep (toSet c.1) s t then ((c.2 : Int) : ℝ) else 0)] at h2
    push_cast at h2
    exact h2
  · have key : ∀ x y : Fin 9, x < y → Primitive (dist D) x y →
        Pays (Maximal' (dist D)) (cutSet c.cuts) (cutWt c.cuts) (c.scale * dist D x y) x y := by
      intro x y hlt hp
      have h1 : payOne flow (fun x => (#[nbr D 0, nbr D 1, nbr D 2, nbr D 3, nbr D 4, nbr D 5, nbr D 6,
          nbr D 7, nbr D 8] : Array Nat).getD x.val 0) c.cuts (c.scale * D.at x y) x y = true := by
        rcases hpay x y with (h | h) | h
        · simp [isPrim_of hp] at h
        · simp at h; exact absurd hlt (not_lt.2 h)
        · exact h
      have h2 := payOne_sound (Dm := Maximal' (dist D)) (fun v i hvi => by
        have := mem_nbr (isMax_of hvi)
        fin_cases v <;> simpa using this) h1
      simpa [dist] using h2
    intro x y hp
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact key x y h1 hp
    · exact absurd h1 hp.1
    · have := (key y x h1 (primitive_symm hd hp)).swap (fun a b => maximal_symm hd)
      rwa [hd.symm x y]

end Checker
end NineSites
