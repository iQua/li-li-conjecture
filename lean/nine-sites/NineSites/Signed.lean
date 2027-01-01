import NineSites.Cut

set_option autoImplicit false

/-!
# The signed cut inequality

`Pays` is the condition checked on each directed link. It quantifies over every bounded
function on the states that respects the prefix order, so it is implied by any transport of the
positive coefficients to negative coefficients at weakly higher states.
-/
namespace NineSites
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A state is a side together with a sign. `true` hides every request originating in the side,
`false` only those internal to it. -/
abbrev State (V : Type) := Finset V × Bool

/-- The order on states induced by inclusion of sides and of hidden request lists. `D` is the
set of ordered requests that may occur. -/
def StateLE (D : V → V → Prop) (s u : State V) : Prop :=
  s.1 ⊆ u.1 ∧ (s.2 = true → u.2 = false → ∀ a ∈ s.1, ∀ b, D a b → b ∈ u.1)

/-- Separation of two sites by a side. -/
def sep (S : Finset V) (x y : V) : Prop := ¬(x ∈ S ↔ y ∈ S)
instance (S : Finset V) (x y : V) : Decidable (sep S x y) := inferInstanceAs (Decidable (¬ _))

/-- The side of `S` containing `x`. -/
def side (S : Finset V) (x : V) : Finset V := if x ∈ S then S else Sᶜ

variable {κ : Type} [Fintype κ]

/-- The upper-set test, in functional form. -/
def Pays (D : V → V → Prop) (S : κ → Finset V) (lam : κ → ℝ) (c : ℝ) (x y : V) : Prop :=
  ∀ (B : ℝ) (f : State V → ℝ), 0 ≤ B →
    (∀ s, x ∈ s.1 → y ∉ s.1 → 0 ≤ f s ∧ f s ≤ B) →
    (∀ s u, x ∈ s.1 → y ∉ u.1 → StateLE D s u → f s ≤ f u) →
    ∑ k, (if sep (S k) x y then lam k * (f (side (S k) x, true) - f (side (S k) x, false)) else 0)
      ≤ c * B

variable {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

/-- The price inequality for one protocol. -/
def Protocol.PriceIneq (P : Protocol V I τ) (d : V → V → ℝ) : Prop :=
  ∑ i, d (P.src i) (P.dst i) * P.rate i ≤ ∑ t, d (P.tail t) (P.head t) * P.cost t

/-- The function on states read off from one transmission. -/
noncomputable def Protocol.stateFn (P : Protocol V I τ) (t : τ) : State V → ℝ
  | (W, true) => P.qcut t W (P.outsideMsgs W)
  | (W, false) => P.qcut t W (P.knownMinus W)

theorem Protocol.stateFn_mono (P : Protocol V I τ) (D : V → V → Prop)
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
    simp only [Protocol.outsideMsgs, mem_filter, mem_univ, true_and]
    exact fun h h' => h (hWU h')
  cases b <;> cases c <;> simp only [Protocol.stateFn]
  · refine P.qcut_mono t hWU hO ?_
    intro i
    simp only [Protocol.knownMinus, mem_filter, mem_univ, true_and]
    exact fun h h' => h ⟨hWU h'.1, hWU h'.2⟩
  · exact P.qcut_mono t hWU hO (hUW.trans hO)
  · refine P.qcut_mono t hWU subset_rfl ?_
    intro i
    simp only [Protocol.knownMinus, Protocol.outsideMsgs, mem_filter, mem_univ, true_and]
    intro hn hs
    refine hn ⟨hWU hs, ?_⟩
    rcases hD i with h | h
    · rw [← h]; exact hWU hs
    · exact hlist rfl rfl _ hs _ h
  · exact P.qcut_mono t hWU subset_rfl hUW

/-- **Signed cuts.** A signed family of cuts that separates every request with weight at least
`a * d` and passes the upper-set test on every directed link proves the price inequality for
every zero-error protocol using only those links and requests. -/
theorem signed_price (P : Protocol V I τ) (d : V → V → ℝ) (hd0 : ∀ x, d x x = 0)
    (L D : V → V → Prop)
    (hL : ∀ t, P.tail t = P.head t ∨ L (P.tail t) (P.head t))
    (hD : ∀ i, P.src i = P.dst i ∨ D (P.src i) (P.dst i))
    (S : κ → Finset V) (lam : κ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcover : ∀ s t, D s t → a * d s t ≤ ∑ k, if sep (S k) s t then lam k else 0)
    (hpay : ∀ x y, L x y → Pays D S lam (a * d x y) x y) :
    P.PriceIneq d := by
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
  have h2 : ∀ W : Finset V, ∑ t, (if sep W (P.tail t) (P.head t) then
      (P.stateFn t (side W (P.tail t), true) - P.stateFn t (side W (P.tail t), false)) else 0) =
      ∑ i, if sep W (P.src i) (P.dst i) then P.rate i else 0 := by
    intro W
    have e := congrArg₂ (· + ·) (P.two_states W) (P.two_states Wᶜ)
    simp only [Protocol.out, Protocol.leaving, sum_filter] at e
    rw [← sum_add_distrib, ← sum_add_distrib] at e
    refine (sum_congr rfl fun t _ => ?_).trans (e.trans (sum_congr rfl fun i _ => ?_))
    · by_cases h1 : P.tail t ∈ W <;> by_cases h2 : P.head t ∈ W <;>
        simp [sep, side, h1, h2, Protocol.stateFn]
    · by_cases h1 : P.src i ∈ W <;> by_cases h2 : P.dst i ∈ W <;> simp [sep, h1, h2]
  -- sum over transmissions
  have h3 := sum_le_sum fun t (_ : t ∈ (univ : Finset τ)) => h1 t
  rw [sum_comm] at h3
  have h4 : ∀ k, ∑ t, (if sep (S k) (P.tail t) (P.head t) then
      lam k * (P.stateFn t (side (S k) (P.tail t), true) -
        P.stateFn t (side (S k) (P.tail t), false)) else 0) =
      ∑ i, (if sep (S k) (P.src i) (P.dst i) then lam k else 0) * P.rate i := by
    intro k
    have := congrArg (lam k * ·) (h2 (S k))
    simp only [mul_sum, mul_ite, mul_zero] at this
    rw [this]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [sum_congr rfl (fun k _ => h4 k), sum_comm] at h3
  have h5 : ∀ i, a * d (P.src i) (P.dst i) * P.rate i ≤
      ∑ k, (if sep (S k) (P.src i) (P.dst i) then lam k else 0) * P.rate i := by
    intro i
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (P.rate_nonneg i)
    rcases hD i with h | h
    · rw [h, hd0]; simp [sep]
    · exact hcover _ _ h
  have h6 := (sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => h5 i).trans h3
  unfold Protocol.PriceIneq
  have e1 : ∑ i, a * d (P.src i) (P.dst i) * P.rate i =
      a * ∑ i, d (P.src i) (P.dst i) * P.rate i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ t, a * d (P.tail t) (P.head t) * P.cost t =
      a * ∑ t, d (P.tail t) (P.head t) * P.cost t := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2] at h6
  exact le_of_mul_le_mul_left h6 ha

end NineSites
