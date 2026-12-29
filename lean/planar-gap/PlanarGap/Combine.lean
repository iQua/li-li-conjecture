import PlanarGap.Network

/-!
# Combining routings, and routings from integer tables
-/

open Finset

namespace PlanarGap

variable {V E J : Type} {N : Net V E} {S : Sess V J} [DecidableEq E] [DecidableEq J]

/-- Multiply all amounts of a routing by `α`. -/
noncomputable def times (α : ℝ) (R : List (Part V E J)) : List (Part V E J) :=
  R.map fun x => ⟨x.sess, x.path, α * x.amount⟩

omit [DecidableEq E] [DecidableEq J] in
theorem Valid.times {α : ℝ} (hα : 0 ≤ α) {R : List (Part V E J)} (h : Valid N S R) :
    Valid N S (times α R) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨mul_nonneg hα (h y hy).1, (h y hy).2⟩

omit [DecidableEq E] [DecidableEq J] in
theorem Valid.append {R R' : List (Part V E J)} (h : Valid N S R) (h' : Valid N S R') :
    Valid N S (R ++ R') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

omit [DecidableEq J] in
theorem used_times (α : ℝ) (R : List (Part V E J)) (e : E) : used (times α R) e = α * used R e := by
  induction R with
  | nil => simp [used, times]
  | cons x R ih =>
    simp only [used, times, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

omit [DecidableEq E] in
theorem served_times (α : ℝ) (R : List (Part V E J)) (j : J) :
    served (times α R) j = α * served R j := by
  induction R with
  | nil => simp [served, times]
  | cons x R ih =>
    simp only [served, times, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split_ifs <;> ring

omit [DecidableEq J] in
theorem used_append (R R' : List (Part V E J)) (e : E) :
    used (R ++ R') e = used R e + used R' e := by simp [used]

omit [DecidableEq E] in
theorem served_append (R R' : List (Part V E J)) (j : J) :
    served (R ++ R') j = served R j + served R' j := by simp [served]

/-- The routing `R` carries the traffic `z` within the capacities `C`. -/
def Carries (N : Net V E) (S : Sess V J) (R : List (Part V E J)) (C : E → ℝ) (z : J → ℝ) : Prop :=
  Valid N S R ∧ (∀ j, z j ≤ served R j) ∧ ∀ e, used R e ≤ C e

theorem Carries.routable {R : List (Part V E J)} {C : E → ℝ} {z : J → ℝ} (h : Carries N S R C z) :
    Routable N S C z := ⟨R, h⟩

/-- Time sharing between two routings. -/
theorem Carries.comb {R R' : List (Part V E J)} {C0 C1 C : E → ℝ} {z0 z1 z : J → ℝ}
    (h0 : Carries N S R C0 z0) (h1 : Carries N S R' C1 z1) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC : ∀ e, α * C0 e + β * C1 e ≤ C e) (hz : ∀ j, z j ≤ α * z0 j + β * z1 j) :
    Carries N S (times α R ++ times β R') C z := by
  obtain ⟨a1, a2, a3⟩ := h0
  obtain ⟨b1, b2, b3⟩ := h1
  refine ⟨Valid.append (Valid.times hα a1) (Valid.times hβ b1), fun j => ?_, fun e => ?_⟩
  · rw [served_append, served_times, served_times]
    have := mul_le_mul_of_nonneg_left (a2 j) hα
    have := mul_le_mul_of_nonneg_left (b2 j) hβ
    linarith [hz j]
  · rw [used_append, used_times, used_times]
    have := mul_le_mul_of_nonneg_left (a3 e) hα
    have := mul_le_mul_of_nonneg_left (b3 e) hβ
    linarith [hC e]

theorem Routable.comb {C0 C1 C : E → ℝ} {z0 z1 z : J → ℝ} (h0 : Routable N S C0 z0)
    (h1 : Routable N S C1 z1) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC : ∀ e, α * C0 e + β * C1 e ≤ C e) (hz : ∀ j, z j ≤ α * z0 j + β * z1 j) :
    Routable N S C z := by
  obtain ⟨R, h⟩ := h0
  obtain ⟨R', h'⟩ := h1
  exact (Carries.comb (R := R) (R' := R') h h' hα hβ hC hz).routable

theorem Routable.mono {C C' : E → ℝ} {z z' : J → ℝ}
    (h : Routable N S C z) (hC : ∀ e, C e ≤ C' e) (hz : ∀ j, z' j ≤ z j) : Routable N S C' z' := by
  obtain ⟨R, a1, a2, a3⟩ := h
  exact ⟨R, a1, fun j => (hz j).trans (a2 j), fun e => (a3 e).trans (hC e)⟩

omit [DecidableEq J] in
theorem CodeRate.mono {C C' : E → ℝ} {w : J → ℝ} {r : ℝ} (h : CodeRate N S C w r)
    (hC : ∀ e, C e ≤ C' e) : CodeRate N S C' w r := by
  obtain ⟨q, v, P, T, hq, hT, h1, h2⟩ := h
  exact ⟨q, v, P, T, hq, hT, fun e => (h1 e).trans (mul_le_mul_of_nonneg_left (hC e) hT.le), h2⟩

/-- Bounds for codes also bound routing. -/
theorem RouteRate.le_of_code [Finite J] {C : E → ℝ} {w : J → ℝ} {r b : ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : RouteRate N S C w r) (hb : ∀ r', CodeRate N S C w r' → r' ≤ b) : r ≤ b := by
  refine le_of_forall_lt fun r' hr' => ?_
  obtain ⟨m, h1, h2⟩ := exists_between hr'
  exact lt_of_lt_of_le h1 (hb m (h.code hw h2))

/-! ### Integer tables -/

/-- A routing table: session, path and amount. -/
abbrev Table (V E J : Type) := List (J × List (E × V) × ℕ)

/-- The routing of a table with amounts in multiples of `1 / D`. -/
noncomputable def ofTable (D : ℕ) (l : Table V E J) : List (Part V E J) :=
  l.map fun y => ⟨y.1, y.2.1, y.2.2 / D⟩

/-- Load of an edge in a table. -/
def usedN (l : Table V E J) (e : E) : ℕ := (l.map fun y => load y.2.1 e * y.2.2).sum

/-- Traffic of a session in a table. -/
def servedN (l : Table V E J) (j : J) : ℕ := (l.map fun y => if y.1 = j then y.2.2 else 0).sum

omit [DecidableEq J] in
theorem used_ofTable (D : ℕ) (l : Table V E J) (e : E) :
    used (ofTable D l) e = (usedN l e : ℝ) / D := by
  induction l with
  | nil => simp [used, ofTable, usedN]
  | cons y l ih =>
    simp only [used, ofTable, usedN, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

omit [DecidableEq E] in
theorem served_ofTable (D : ℕ) (l : Table V E J) (j : J) :
    served (ofTable D l) j = (servedN l j : ℝ) / D := by
  induction l with
  | nil => simp [served, ofTable, servedN]
  | cons y l ih =>
    simp only [served, ofTable, servedN, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; split_ifs <;> ring

theorem carries_ofTable {D : ℕ} (hD : 0 < D) {l : Table V E J}
    (h : ∀ y ∈ l, N.IsPath (S.src y.1) y.2.1 (S.dst y.1)) {C : E → ℝ} {z : J → ℝ}
    (hC : ∀ e, (usedN l e : ℝ) ≤ D * C e) (hz : ∀ j, D * z j ≤ servedN l j) :
    Carries N S (ofTable D l) C z := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨?_, fun j => ?_, fun e => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨by positivity, h y hy⟩
  · rw [served_ofTable, le_div_iff₀ hD', mul_comm]; exact hz j
  · rw [used_ofTable, div_le_iff₀ hD', mul_comm]; exact hC e

/-- Read a table of numbers. -/
def readTable (f : ℕ → J) (l : List (ℕ × List (ℕ × ℕ) × ℕ)) : Table (Fin 29) (Fin 52) J :=
  l.map fun y => (f y.1, y.2.1.map fun s => (Fin.ofNat 52 s.1, Fin.ofNat 29 s.2), y.2.2)

end PlanarGap
