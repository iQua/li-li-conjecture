import NineSites.Signed
import NineSites.Loss.Residual

set_option autoImplicit false

/-! # The signed cut inequality, with losses -/
namespace NineSites
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {κ : Type} [Fintype κ]
variable {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

/-- The price inequality for one protocol, with an error proportional to the loss. -/
def Noisy.PriceIneq (P : Noisy V I τ) (d : V → V → ℝ) (K : ℝ) : Prop :=
  ∑ i, d (P.src i) (P.dst i) * P.rate i ≤ ∑ t, d (P.tail t) (P.head t) * P.cost t + K * P.loss

/-- The function on states read off from one transmission. -/
noncomputable def Noisy.stateFn (P : Noisy V I τ) (t : τ) : State V → ℝ
  | (W, true) => P.qcut t W (P.outsideMsgs W)
  | (W, false) => P.qcut t W (P.knownMinus W)

theorem Noisy.stateFn_mono (P : Noisy V I τ) (D : V → V → Prop)
    (hD : ∀ i, P.src i = P.dst i ∨ D (P.src i) (P.dst i)) (t : τ) (s u : State V)
    (h : StateLE D s u) : P.stateFn t s ≤ P.stateFn t u := by
  obtain ⟨W, b⟩ := s
  obtain ⟨U, c⟩ := u
  obtain ⟨hWU, hlist⟩ := h
  have hO : P.outsideMsgs W ⊆ P.knownMinus W := by
    classical
    rw [P.knownMinus_eq]; exact subset_union_left
  have hUW : P.outsideMsgs U ⊆ P.outsideMsgs W := by
    intro i
    simp only [Noisy.outsideMsgs, mem_filter, mem_univ, true_and]
    exact fun h h' => h (hWU h')
  cases b <;> cases c <;> simp only [Noisy.stateFn]
  · refine P.qcut_mono t hWU hO ?_
    intro i
    simp only [Noisy.knownMinus, mem_filter, mem_univ, true_and]
    exact fun h h' => h ⟨hWU h'.1, hWU h'.2⟩
  · exact P.qcut_mono t hWU hO (hUW.trans hO)
  · refine P.qcut_mono t hWU subset_rfl ?_
    intro i
    simp only [Noisy.knownMinus, Noisy.outsideMsgs, mem_filter, mem_univ, true_and]
    intro hn hs
    refine hn ⟨hWU hs, ?_⟩
    rcases hD i with h | h
    · rw [← h]; exact hWU hs
    · exact hlist rfl rfl _ hs _ h
  · exact P.qcut_mono t hWU subset_rfl hUW

/-- **Signed cuts.** A signed family of cuts that separates every request with weight at least
`a * d` and passes the upper-set test on every directed link proves the price inequality, with an
error, for every protocol using only those links and requests. -/
theorem signed_price_loss (P : Noisy V I τ) (d : V → V → ℝ) (hd0 : ∀ x, d x x = 0)
    (L D : V → V → Prop)
    (hL : ∀ t, P.tail t = P.head t ∨ L (P.tail t) (P.head t))
    (hD : ∀ i, P.src i = P.dst i ∨ D (P.src i) (P.dst i))
    (S : κ → Finset V) (lam : κ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcover : ∀ s t, D s t → a * d s t ≤ ∑ k, if sep (S k) s t then lam k else 0)
    (hpay : ∀ x y, L x y → Pays D S lam (a * d x y) x y) :
    P.PriceIneq d (2 * (∑ k, |lam k|) / a) := by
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
  have h2 : ∀ W : Finset V, |∑ t, (if sep W (P.tail t) (P.head t) then
      (P.stateFn t (side W (P.tail t), true) - P.stateFn t (side W (P.tail t), false)) else 0) -
      ∑ i, if sep W (P.src i) (P.dst i) then P.rate i else 0| ≤ 2 * P.loss := by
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
    have := P.loss_nonneg
    rw [f1, f2, abs_le]
    constructor <;> linarith
  -- sum over transmissions
  have h3 := sum_le_sum fun t (_ : t ∈ (univ : Finset τ)) => h1 t
  rw [sum_comm] at h3
  have h4 : ∀ k, ∑ i, (if sep (S k) (P.src i) (P.dst i) then lam k else 0) * P.rate i -
      |lam k| * (2 * P.loss) ≤ ∑ t, (if sep (S k) (P.tail t) (P.head t) then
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
    have h := mul_le_mul_of_nonneg_left (h2 (S k)) (abs_nonneg (lam k))
    rw [← abs_mul, mul_sub] at h
    have := (abs_le.1 h).1
    linarith
  have h7 := (sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => h4 k).trans h3
  rw [sum_sub_distrib, sum_comm, ← sum_mul (f := fun k => |lam k|)] at h7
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
  have e3 : a * (∑ t, d (P.tail t) (P.head t) * P.cost t + 2 * (∑ k, |lam k|) / a * P.loss) =
      a * ∑ t, d (P.tail t) (P.head t) * P.cost t + (∑ k, |lam k|) * (2 * P.loss) := by
    field_simp
  rw [e3]
  linarith

end NineSites
