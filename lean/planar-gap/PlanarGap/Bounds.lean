import PlanarGap.Model

/-!
# Two upper bounds

* `Code.cut`: a cut bounds every code, for arbitrary functions and alphabets.
* `Routable.weighted`: a weighted distance bound for fractional routing.
-/

open Finset

namespace PlanarGap

variable {V E J : Type} {N : Net V E} {S : Sess V J}

/-- The edge `e` has exactly one end in `X`. -/
def Net.Crosses (N : Net V E) (X : V → Prop) (e : E) : Prop :=
  ¬ (X (N.ends e).1 ↔ X (N.ends e).2)

/-! ### Cuts bound coding -/

namespace Code

variable {q : ℕ} {v : J → ℕ}

section
variable (X : V → Prop) [DecidablePred X]

/-- Extend an assignment of the messages that enter `X` by a fixed symbol elsewhere. -/
def extend (hq : 2 ≤ q) (S : Sess V J) (y : {m : Sym v // ¬ X (S.src m.1) ∧ X (S.dst m.1)} → Fin q) :
    Sym v → Fin q :=
  fun m => if h : ¬ X (S.src m.1) ∧ X (S.dst m.1) then y ⟨m, h⟩ else ⟨0, by omega⟩

/-- The messages that `X` demands from outside are determined by the symbols sent into `X`. -/
theorem half [Fintype J] (hq : 2 ≤ q) (P : Code N S (Fin q) v) :
    Fintype.card {m : Sym v // ¬ X (S.src m.1) ∧ X (S.dst m.1)} ≤
      Fintype.card {i : P.ι // ¬ X (P.tx i) ∧ X (P.rx i)} := by
  classical
  let Φ : ({m : Sym v // ¬ X (S.src m.1) ∧ X (S.dst m.1)} → Fin q) →
      ({i : P.ι // ¬ X (P.tx i) ∧ X (P.rx i)} → Fin q) :=
    fun y i => P.val i.1 (extend X hq S y)
  have inj : Function.Injective Φ := by
    intro y y' h
    have src_in : ∀ m : Sym v, X (S.src m.1) → extend X hq S y m = extend X hq S y' m := by
      intro m hm
      simp [extend, hm]
    have recv : ∀ n k, P.time k < n → X (P.rx k) →
        P.val k (extend X hq S y) = P.val k (extend X hq S y') := by
      intro n
      induction n with
      | zero => intro k hk; omega
      | succ n ih =>
        intro k hk hX
        by_cases ht : X (P.tx k)
        · apply P.causal
          · intro m hm; exact src_in m (hm ▸ ht)
          · intro l hl hlt; exact ih l (by omega) (hl ▸ ht)
        · exact congrFun h ⟨k, ht, hX⟩
    funext m
    have := P.decode m.1 (extend X hq S y) (extend X hq S y')
      (fun m' hm' => src_in m' (hm' ▸ m.2.2))
      (fun k hk => recv (P.time k + 1) k (by omega) (hk ▸ m.2.2))
    simpa [extend, m.2.1, m.2.2] using this
  have := Fintype.card_le_of_injective Φ inj
  simp only [Fintype.card_fun, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by omega)).mp this

end

/-- The cut bound for codes. Transmissions across the cut, in both directions together, are at
least as many as the symbols of the sessions that the cut separates. -/
theorem cut [Fintype J] [Fintype E] [DecidableEq E] (hq : 2 ≤ q) (P : Code N S (Fin q) v)
    (X : V → Prop) [DecidablePred X] [DecidablePred (N.Crosses X)] :
    ∑ j with ¬ (X (S.src j) ↔ X (S.dst j)), v j ≤ ∑ e with N.Crosses X e, P.count e := by
  classical
  have a := P.half X hq
  have b := P.half (fun u => ¬ X u) hq
  simp only [not_not] at b
  have left : ∑ j with ¬ (X (S.src j) ↔ X (S.dst j)), v j =
      Fintype.card {m : Sym v // ¬ X (S.src m.1) ∧ X (S.dst m.1)} +
      Fintype.card {m : Sym v // X (S.src m.1) ∧ ¬ X (S.dst m.1)} := by
    have e1 : ∀ Q : J → Prop, [DecidablePred Q] →
        Fintype.card {m : Sym v // Q m.1} = ∑ j with Q j, v j := by
      intro Q _
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : Q j <;> simp [h]
    rw [e1 (fun j => ¬ X (S.src j) ∧ X (S.dst j)), e1 (fun j => X (S.src j) ∧ ¬ X (S.dst j)),
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : X (S.src j) <;> by_cases h2 : X (S.dst j) <;> simp [h1, h2]
  have right : ∑ e with N.Crosses X e, P.count e =
      Fintype.card {i : P.ι // ¬ X (P.tx i) ∧ X (P.rx i)} +
      Fintype.card {i : P.ι // X (P.tx i) ∧ ¬ X (P.rx i)} := by
    have e2 : ∑ e with N.Crosses X e, P.count e =
        (univ.filter fun i => N.Crosses X (P.edge i)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := P.edge) (t := univ.filter (N.Crosses X))
        (by intro i hi; simpa using hi)]
      refine Finset.sum_congr rfl fun e he => ?_
      unfold Code.count
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      constructor
      · intro h; exact ⟨h ▸ he, h⟩
      · intro h; exact h.2
    rw [e2, Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      have key : N.Crosses X (P.edge i) ↔
          (¬ X (P.tx i) ∧ X (P.rx i)) ∨ (X (P.tx i) ∧ ¬ X (P.rx i)) := by
        unfold Net.Crosses
        rcases P.joins i with h | h <;> rw [h] <;>
          by_cases h1 : X (P.tx i) <;> by_cases h2 : X (P.rx i) <;> simp [h1, h2]
      simp only [mem_filter, mem_univ, true_and, mem_union, key]
    · rw [Finset.disjoint_filter]
      intro i _ h h'; exact h.1 h'.1
  rw [left, right]
  exact Nat.add_le_add a b

end Code

/-- The cut bound for rates: `r` times the separated demand is at most the capacity of the cut. -/
theorem CodeRate.cut [Fintype J] [Fintype E] [DecidableEq E] {C : E → ℝ} {w : J → ℝ} {r : ℝ}
    (h : CodeRate N S C w r) (X : V → Prop) [DecidablePred X] [DecidablePred (N.Crosses X)] :
    r * ∑ j with ¬ (X (S.src j) ↔ X (S.dst j)), w j ≤ ∑ e with N.Crosses X e, C e := by
  obtain ⟨q, v, P, T, hq, hT, hC, hv⟩ := h
  have hc := P.cut hq X
  have hc' : (∑ j with ¬ (X (S.src j) ↔ X (S.dst j)), (v j : ℝ)) ≤
      ∑ e with N.Crosses X e, (P.count e : ℝ) := by exact_mod_cast hc
  have h1 : T * (r * ∑ j with ¬ (X (S.src j) ↔ X (S.dst j)), w j) ≤
      ∑ j with ¬ (X (S.src j) ↔ X (S.dst j)), (v j : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hv j
  have h2 : ∑ e with N.Crosses X e, (P.count e : ℝ) ≤ T * ∑ e with N.Crosses X e, C e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => hC e
  exact le_of_mul_le_mul_left (h1.trans (hc'.trans h2)) hT

/-! ### Weighted distances bound routing -/

/-- Length of a walk for the edge lengths `l`. -/
def len [Fintype E] [DecidableEq E] (l : E → ℝ) (p : List (E × V)) : ℝ :=
  ∑ e, (load p e : ℝ) * l e

section
variable [Fintype E] [DecidableEq E]

@[simp] theorem len_nil (l : E → ℝ) : len l ([] : List (E × V)) = 0 := by simp [len, load]

@[simp] theorem len_cons (l : E → ℝ) (x : E × V) (p : List (E × V)) :
    len l (x :: p) = l x.1 + len l p := by
  unfold len
  have : ∀ e, (load (x :: p) e : ℝ) * l e = (if x.1 = e then l e else 0) + (load p e : ℝ) * l e := by
    intro e
    by_cases h : x.1 = e
    · simp [load, h]; ring
    · simp [load, h]
  simp_rw [this, Finset.sum_add_distrib]
  simp

theorem len_nonneg {l : E → ℝ} (hl : ∀ e, 0 ≤ l e) (p : List (E × V)) : 0 ≤ len l p :=
  Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hl e)

/-- A potential that changes by at most `l e` along each edge bounds the length of every walk. -/
theorem potential_le {l : E → ℝ} (φ : V → ℝ)
    (h : ∀ e, |φ (N.ends e).1 - φ (N.ends e).2| ≤ l e) :
    ∀ (p : List (E × V)) (a b : V), N.IsWalk a p b → φ b - φ a ≤ len l p
  | [], a, b, hw => by
    have : a = b := hw
    simp [this]
  | x :: p, a, b, hw => by
    have ih := potential_le φ h p x.2 b hw.2
    have hx := h x.1
    rw [len_cons]
    rcases hw.1 with h1 | h1 <;> rw [h1] at hx <;> have := abs_le.mp hx <;> dsimp at this <;>
      linarith [this.1, this.2]

theorem used_sum [DecidableEq J] (l : E → ℝ) (R : List (Part V E J)) :
    ∑ e, l e * used R e = (R.map fun x => len l x.path * x.amount).sum := by
  induction R with
  | nil => simp [used]
  | cons x R ih =>
    have : ∀ e, l e * used (x :: R) e = (load x.path e : ℝ) * l e * x.amount + l e * used R e := by
      intro e; simp [used]; ring
    simp_rw [this, Finset.sum_add_distrib, ih]
    simp [len, Finset.sum_mul]

omit [Fintype E] [DecidableEq E] in
theorem served_sum [Fintype J] [DecidableEq J] (d : J → ℝ) (R : List (Part V E J)) :
    ∑ j, d j * served R j = (R.map fun x => d x.sess * x.amount).sum := by
  induction R with
  | nil => simp [served]
  | cons x R ih =>
    have : ∀ j, d j * served (x :: R) j =
        (if x.sess = j then d j * x.amount else 0) + d j * served R j := by
      intro j; by_cases h : x.sess = j <;> simp [served, h]; ring
    simp_rw [this, Finset.sum_add_distrib, ih]
    simp

/-- Weak duality. If every path of session `j` has length at least `d j`, then the traffic weighted
by `d` is at most the capacity weighted by the lengths. -/
theorem Routable.weighted [Fintype J] [DecidableEq J] {C : E → ℝ} {z : J → ℝ}
    (h : Routable N S C z) {l : E → ℝ} (hl : ∀ e, 0 ≤ l e) {d : J → ℝ} (hd0 : ∀ j, 0 ≤ d j)
    (hd : ∀ j p, N.IsPath (S.src j) p (S.dst j) → d j ≤ len l p) :
    ∑ j, d j * z j ≤ ∑ e, l e * C e := by
  obtain ⟨R, hR, hz, hC⟩ := h
  calc ∑ j, d j * z j ≤ ∑ j, d j * served R j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (hd0 j)
    _ = (R.map fun x => d x.sess * x.amount).sum := served_sum d R
    _ ≤ (R.map fun x => len l x.path * x.amount).sum := by
        apply List.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_right (hd _ _ (hR x hx).2) (hR x hx).1
    _ = ∑ e, l e * used R e := (used_sum l R).symm
    _ ≤ ∑ e, l e * C e := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hC e) (hl e)

end

end PlanarGap
