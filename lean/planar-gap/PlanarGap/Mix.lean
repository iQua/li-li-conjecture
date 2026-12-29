import PlanarGap.Compose

/-!
# A code together with paths

`mix`: run `lam` copies of a code per unit of time and leave the rest of the traffic to a
fractional routing in the rest of the capacities. Every rate below the resulting one is achieved
by a single code.
-/

open Finset Filter

set_option linter.unusedSectionVars false

namespace PlanarGap

variable {V E J : Type} {N : Net V E} {S : Sess V J} [DecidableEq E] [DecidableEq J]

/-- All parts of a routing have nonnegative amounts and use simple paths of their sessions. -/
def Valid (N : Net V E) (S : Sess V J) (R : List (Part V E J)) : Prop :=
  ∀ x ∈ R, 0 ≤ x.amount ∧ N.IsPath (S.src x.sess) x.path (S.dst x.sess)

theorem used_nonneg {R : List (Part V E J)} (hR : Valid N S R) (e : E) : 0 ≤ used R e := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (hR x hx).1

theorem served_nonneg {R : List (Part V E J)} (hR : Valid N S R) (j : J) : 0 ≤ served R j := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  split_ifs
  · exact (hR x hx).1
  · exact le_refl _

/-- A set of protocols that contains all paths and is closed under addition. -/
structure Family (N : Net V E) (S : Sess V J) (Pr : (E → ℕ) → (J → ℕ) → Prop) : Prop where
  zero : Pr 0 0
  add : ∀ {u u' v v'}, Pr u v → Pr u' v' → Pr (u + u') (v + v')
  path : ∀ {j p}, N.IsWalk (S.src j) p (S.dst j) → Pr (load p) fun j' => if j = j' then 1 else 0

theorem Family.smul {Pr : (E → ℕ) → (J → ℕ) → Prop} (H : Family N S Pr) {u : E → ℕ} {v : J → ℕ}
    (h : Pr u v) (M : ℕ) : Pr (M • u) (M • v) := by
  induction M with
  | zero => simpa using H.zero
  | succ M ih => simpa [add_smul] using H.add ih h

theorem ach_family (q : ℕ) : Family N S (Ach N S q) := ⟨Ach.zero, Ach.add, Ach.path⟩

theorem linAch_family (F : Type) [Field F] : Family N S (LinAch N S F) :=
  ⟨LinAch.zero, LinAch.add, LinAch.path⟩

/-- Rounding a routing down to integral multiples of paths. -/
theorem Family.round_paths {Pr : (E → ℕ) → (J → ℕ) → Prop} (H : Family N S Pr) (M : ℕ) : ∀ R : List (Part V E J), Valid N S R →
    ∃ (U : E → ℕ) (W : J → ℕ), Pr U W ∧ (∀ e, (U e : ℝ) ≤ M * used R e) ∧
      (∀ j, M * served R j - R.length ≤ (W j : ℝ))
  | [], _ => ⟨0, 0, H.zero, by simp [used], by simp [served]⟩
  | x :: R, h => by
    obtain ⟨U, W, h1, h2, h3⟩ := H.round_paths M R (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    have hpos : 0 ≤ (M : ℝ) * x.amount := mul_nonneg (Nat.cast_nonneg _) hx.1
    refine ⟨⌊(M : ℝ) * x.amount⌋₊ • load x.path + U,
      ⌊(M : ℝ) * x.amount⌋₊ • (fun j' => if x.sess = j' then 1 else 0) + W,
      H.add (H.smul (H.path hx.2.1) _) h1, ?_, ?_⟩
    · intro e
      have a := Nat.floor_le hpos
      have : ((⌊(M : ℝ) * x.amount⌋₊ : ℝ)) * (load x.path e : ℝ) ≤ M * x.amount * load x.path e :=
        mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, used,
        List.map_cons, List.sum_cons]
      have b := h2 e
      simp only [used] at b
      nlinarith
    · intro j
      have a := Nat.lt_floor_add_one ((M : ℝ) * x.amount)
      have b := h3 j
      simp only [served] at b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, served,
        List.map_cons, List.sum_cons, List.length_cons]
      by_cases hj : x.sess = j
      · simp only [hj, ite_true]; push_cast; nlinarith
      · simp only [hj, ite_false]; push_cast; nlinarith

/-- `lam` copies of a member of the family per unit of time together with a routing are approached
by single members of the family. -/
theorem Family.mix [Finite J] {Pr : (E → ℕ) → (J → ℕ) → Prop} (H : Family N S Pr) {u : E → ℕ}
    {v : J → ℕ} (hP : Pr u v)
    {lam : ℝ} (hl : 0 ≤ lam) {R : List (Part V E J)} (hR : Valid N S R)
    {C : E → ℝ} {w : J → ℝ} {r r' : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hC : ∀ e, lam * u e + used R e ≤ C e)
    (hr : ∀ j, r * w j ≤ lam * v j + served R j) (hlt : r' < r) :
    ∃ (U : E → ℕ) (W : J → ℕ) (T : ℝ), Pr U W ∧ 0 < T ∧ (∀ e, (U e : ℝ) ≤ T * C e) ∧
      ∀ j, T * (r' * w j) ≤ W j := by
  have ev : ∀ᶠ M : ℕ in atTop, ∀ j, 0 < w j →
      (v j : ℝ) + R.length ≤ M * ((r - r') * w j) := by
    rw [eventually_all]
    intro j
    by_cases hj : 0 < w j
    · have hp : 0 < (r - r') * w j := mul_pos (by linarith) hj
      obtain ⟨M0, hM0⟩ := exists_nat_ge (((v j : ℝ) + R.length) / ((r - r') * w j))
      filter_upwards [eventually_ge_atTop M0] with M hM _
      have : ((v j : ℝ) + R.length) / ((r - r') * w j) ≤ M :=
        hM0.trans (by exact_mod_cast hM)
      exact (div_le_iff₀ hp).mp this
    · exact Eventually.of_forall fun M h => absurd h hj
  obtain ⟨M, hM, hM1⟩ := (ev.and (eventually_ge_atTop 1)).exists
  obtain ⟨U, W, h1, h2, h3⟩ := H.round_paths M R hR
  have hpos : 0 ≤ (M : ℝ) * lam := mul_nonneg (Nat.cast_nonneg _) hl
  refine ⟨_, _, M, H.add (H.smul hP ⌊(M : ℝ) * lam⌋₊) h1, by exact_mod_cast hM1, ?_, ?_⟩
  · intro e
    have a := mul_le_mul_of_nonneg_right (Nat.floor_le hpos) (Nat.cast_nonneg (α := ℝ) (u e))
    have b := mul_le_mul_of_nonneg_left (hC e) (Nat.cast_nonneg (α := ℝ) M)
    have c := h2 e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
    nlinarith
  · intro j
    have a := Nat.lt_floor_add_one ((M : ℝ) * lam)
    have b := h3 j
    have c := mul_le_mul_of_nonneg_left (hr j) (Nat.cast_nonneg (α := ℝ) M)
    have d : (M : ℝ) * lam * v j ≤ (⌊(M : ℝ) * lam⌋₊ : ℝ) * v j + v j := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (v j)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
    rcases (hw j).lt_or_eq with hj | hj
    · have := hM j hj
      nlinarith
    · rw [← hj]
      simp only [mul_zero]
      positivity

theorem mix [Finite J] {q : ℕ} (hq : 2 ≤ q) {u : E → ℕ} {v : J → ℕ} (hP : Ach N S q u v)
    {lam : ℝ} (hl : 0 ≤ lam) {R : List (Part V E J)} (hR : Valid N S R)
    {C : E → ℝ} {w : J → ℝ} {r r' : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hC : ∀ e, lam * u e + used R e ≤ C e)
    (hr : ∀ j, r * w j ≤ lam * v j + served R j) (hlt : r' < r) : CodeRate N S C w r' := by
  obtain ⟨U, W, T, ⟨P, hP⟩, hT, h1, h2⟩ := (ach_family q).mix hP hl hR hw hC hr hlt
  exact ⟨q, W, P, T, hq, hT, fun e => by rw [hP]; exact h1 e, h2⟩

/-- Coding achieves every rate below a routing rate. -/
theorem RouteRate.code [Finite J] {C : E → ℝ} {w : J → ℝ} {r r' : ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : RouteRate N S C w r) (hlt : r' < r) : CodeRate N S C w r' := by
  obtain ⟨R, hR, hz, hC⟩ := h
  exact mix (q := 2) (le_refl _) Ach.zero (le_refl 0) hR hw (by simpa using hC)
    (by simpa using hz) hlt

end PlanarGap
