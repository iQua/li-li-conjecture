import PlanarGap.Separate
import PlanarGap.Flow

/-!
# When does coding beat routing?

Fix a graph and terminal pairs. A pair `(a, b)` of nonnegative vectors is a *valid inequality* if
`b z ≤ a C` whenever the traffic `z` can be routed within the capacities `C`. It is *tight* at
`(C, w)` if equality holds for `z = r w`, where `r` is the best routing rate.

A protocol with `u e` transmissions on every edge that delivers `v j` symbols to every session
*improves* the inequality if `a u < b v`.

* `gain_iff`: coding beats routing if and only if one protocol improves every tight inequality.
* `beats_of_improves`: this protocol, combined with paths, then beats routing.
* `finite_list`: finitely many protocols and edge lengths settle all capacities and demands.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PlanarGap

variable {V E J : Type} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J]

/-- `b z ≤ a C` holds for all traffic `z` that can be routed within `C`. -/
def IsValid (N : Net V E) (S : Sess V J) (a : E → ℝ) (b : J → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧ (∀ j, 0 ≤ b j) ∧
    ∀ (C : E → ℝ) (z : J → ℝ), (∀ e, 0 ≤ C e) → (∀ j, 0 ≤ z j) → Routable N S C z →
      ∑ j, b j * z j ≤ ∑ e, a e * C e

/-- The valid inequality `b z ≤ a C` holds with equality at the best routing. Trivial inequalities
with `b = 0` are excluded. -/
def IsTight (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ) (a : E → ℝ) (b : J → ℝ) : Prop :=
  IsValid N S a b ∧ (∃ j, b j ≠ 0) ∧
    ∃ r, IsGreatest {r | RouteRate N S C w r} r ∧ ∑ e, a e * C e = ∑ j, b j * (r * w j)

/-- The protocol with counts `u` and `v` violates `b v ≤ a u`. -/
def Improves (u : E → ℕ) (v : J → ℕ) (a : E → ℝ) (b : J → ℝ) : Prop :=
  ∑ e, a e * u e < ∑ j, b j * v j

/-- `lam` copies of the protocol per unit of time together with paths beat every routing. -/
def Beats (N : Net V E) (S : Sess V J) (u : E → ℕ) (v : J → ℕ) (C : E → ℝ) (w : J → ℝ) : Prop :=
  ∃ (r lam : ℝ) (R : List (Part V E J)), 0 ≤ lam ∧ Valid N S R ∧
    (∀ e, lam * u e + used R e ≤ C e) ∧ (∀ j, r * w j ≤ lam * v j + served R j) ∧
    ∀ r', RouteRate N S C w r' → r' < r

/-- The least length of a path from `a` to `b`. -/
noncomputable def Net.dist (N : Net V E) (l : E → ℝ) (a b : V) : ℝ :=
  sInf {x | ∃ p, N.IsPath a p b ∧ len l p = x}

variable {N : Net V E} {S : Sess V J}

theorem len_eq (a : E → ℝ) (p : List (E × V)) : len a p = ∑ e, a e * (load p e : ℝ) :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Valid inequalities bound every path, and this is all that they say. -/
theorem isValid_iff {a : E → ℝ} {b : J → ℝ} : IsValid N S a b ↔
    (∀ e, 0 ≤ a e) ∧ (∀ j, 0 ≤ b j) ∧
      ∀ j p, N.IsPath (S.src j) p (S.dst j) → b j ≤ len a p := by
  constructor
  · rintro ⟨ha, hb, h⟩
    refine ⟨ha, hb, fun j p hp => ?_⟩
    have := h (fun e => load p e) (fun j' => if j = j' then 1 else 0)
      (fun e => Nat.cast_nonneg _) (fun j' => by split_ifs <;> norm_num)
      ⟨[⟨j, p, 1⟩], by simpa using hp, by simp [served], by simp [used]⟩
    rw [len_eq]
    simpa using this
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, fun C z _ _ hz => hz.weighted ha hb h⟩

/-! ### Codes against an inequality that no protocol improves -/

theorem not_improves_of_two {a : E → ℝ} {b : J → ℝ}
    (h : ∀ u v, Ach N S 2 u v → ¬ Improves u v a b) {q : ℕ} (hq : 2 ≤ q) {u : E → ℕ} {v : J → ℕ}
    (hP : Ach N S q u v) : ¬ Improves u v a b := by
  intro himp
  unfold Improves at himp
  set x := ∑ e, a e * (u e : ℝ) with hx
  set y := ∑ j, b j * (v j : ℝ) with hy
  -- encode `n` symbols in `k` or `k + 1` bits
  have step : ∀ n : ℕ, (Nat.log 2 (q ^ n) : ℝ) * (y - x) ≤ x := by
    intro n
    have hne : q ^ n ≠ 0 := pow_ne_zero _ (by omega)
    have := h _ _ (hP.recode (Nat.pow_log_le_self 2 hne)
      (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (q ^ n)).le)
    unfold Improves at this
    push Not at this
    push_cast at this
    have e1 : ∑ j, b j * ((v j : ℝ) * (Nat.log 2 (q ^ n) : ℝ)) = y * Nat.log 2 (q ^ n) := by
      rw [hy, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ e, a e * ((u e : ℝ) * ((Nat.log 2 (q ^ n) : ℝ) + 1)) =
        x * (Nat.log 2 (q ^ n) + 1) := by
      rw [hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2] at this
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (x / (y - x))
  have hd : 0 < y - x := by linarith
  rw [div_lt_iff₀ hd] at hn
  have h1 : n ≤ Nat.log 2 (q ^ n) := by
    refine (Nat.le_log_iff_pow_le (by norm_num) (pow_ne_zero _ (by omega))).mpr ?_
    exact Nat.pow_le_pow_left hq n
  have h2 : (n : ℝ) ≤ Nat.log 2 (q ^ n) := by exact_mod_cast h1
  have := step n
  nlinarith

/-- An inequality that no protocol improves bounds all codes. -/
theorem CodeRate.weighted {a : E → ℝ} {b : J → ℝ} (ha : ∀ e, 0 ≤ a e) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ u v, Ach N S 2 u v → ¬ Improves u v a b) {C : E → ℝ} {w : J → ℝ} {r : ℝ}
    (hr : CodeRate N S C w r) : ∑ j, b j * (r * w j) ≤ ∑ e, a e * C e := by
  obtain ⟨q, v, P, T, hq, hT, hC, hv⟩ := hr
  have := not_improves_of_two h hq (u := fun e => P.count e) ⟨P, fun _ => rfl⟩
  unfold Improves at this
  push Not at this
  have h1 : T * ∑ j, b j * (r * w j) ≤ ∑ j, b j * (v j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hv j) (hb j)
    linarith
  have h2 : ∑ e, a e * (P.count e : ℝ) ≤ T * ∑ e, a e * C e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have := mul_le_mul_of_nonneg_left (hC e) (ha e)
    linarith
  exact le_of_mul_le_mul_left (h1.trans (this.trans h2)) hT

/-! ### The main dichotomy -/

section
variable [Finite V]

theorem Beats.gain {q : ℕ} (hq : 2 ≤ q) {u : E → ℕ} {v : J → ℕ} (hP : Ach N S q u v)
    {C : E → ℝ} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (h : Beats N S u v C w)
    (hflow : ∃ r, IsGreatest {r | RouteRate N S C w r} r) : Gain N S C w := by
  obtain ⟨r, lam, R, hl, hR, hC, hv, hr⟩ := h
  obtain ⟨f, hf1, hf2⟩ := hflow
  obtain ⟨m, hm1, hm2⟩ := exists_between (hr f hf1)
  exact ⟨m, mix hq hP hl hR hw hC hv hm2, fun r' h' => lt_of_le_of_lt (hf2 h') hm1⟩

/-- If a protocol together with paths does not beat routing, then it misses a tight inequality. -/
theorem beats_or [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j) (u : E → ℕ) (v : J → ℕ)
    {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ} (hw : ∀ j, 0 < w j) :
    Beats N S u v C w ∨ ∃ a b, IsTight N S C w a b ∧ ¬ Improves u v a b := by
  obtain ⟨r, hr⟩ := exists_flow (N := N) hne (fun e => (hC e).le) hw
  let P : AddSubmonoid ((E → ℝ) × (J → ℝ)) :=
    { carrier := {x | ∃ (n : ℕ) (R : List (Part V E J)), Valid N S R ∧
        (∀ e, x.1 e = n * u e + used R e) ∧ ∀ j, x.2 j = n * v j + served R j}
      zero_mem' := ⟨0, [], by simp [Valid], by simp [used], by simp [served]⟩
      add_mem' := by
        rintro x y ⟨n, R, h1, h2, h3⟩ ⟨n', R', h1', h2', h3'⟩
        refine ⟨n + n', R ++ R', ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact h1 z hz
          · exact h1' z hz
        · intro e
          show x.1 e + y.1 e = _
          rw [h2, h2']; simp [used]; ring
        · intro j
          show x.2 j + y.2 j = _
          rw [h3, h3']; simp [served]; ring }
  rcases separate P (C := C) (w := w) (r := r) hC with
    ⟨p, ⟨n, R, h1, h2, h3⟩, T, hT, r', hr', h4, h5⟩ | ⟨a, b, ha, hb, hb', h1, h2⟩
  · left
    refine ⟨r', n / T, R.map fun x => ⟨x.sess, x.path, x.amount / T⟩, by positivity, ?_, ?_, ?_,
      fun r'' h => lt_of_le_of_lt (hr.2 h) hr'⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨div_nonneg (h1 y hy).1 hT.le, (h1 y hy).2⟩
    · intro e
      have e1 : used (R.map fun x => (⟨x.sess, x.path, x.amount / T⟩ : Part V E J)) e =
          used R e / T := by
        unfold used
        rw [List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp]; ring
      have := h4 e
      rw [h2] at this
      rw [e1, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hT]
      linarith
    · intro j
      have e1 : served (R.map fun x => (⟨x.sess, x.path, x.amount / T⟩ : Part V E J)) j =
          served R j / T := by
        unfold served
        rw [List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp]
        split_ifs <;> ring
      have := h5 j
      rw [h3] at this
      rw [e1, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hT]
      linarith
  · right
    have hval : IsValid N S a b := by
      rw [isValid_iff]
      refine ⟨ha, hb, fun j p hp => ?_⟩
      have := h1 (fun e => load p e, fun j' => if j = j' then 1 else 0)
        ⟨0, [⟨j, p, 1⟩], by simpa [Valid] using hp, by simp [used], by simp [served]⟩
      rw [len_eq]
      simpa using this
    have htight : ∑ e, a e * C e = ∑ j, b j * (r * w j) := by
      refine le_antisymm ?_ ((isValid_iff.mp hval) |> fun h => hr.1.weighted h.1 h.2.1 h.2.2)
      refine h2.trans (le_of_eq ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨a, b, ⟨hval, hb', r, hr, htight⟩, ?_⟩
    unfold Improves
    push Not
    exact h1 (fun e => u e, fun j => v j)
      ⟨1, [], by simp [Valid], by simp [used], by simp [served]⟩

/-- If no code beats routing, then some tight inequality is improved by no protocol. -/
theorem gain_or [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j)
    {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ} (hw : ∀ j, 0 < w j) :
    Gain N S C w ∨ ∃ a b, IsTight N S C w a b ∧
      ∀ q u v, 2 ≤ q → Ach N S q u v → ¬ Improves u v a b := by
  obtain ⟨r, hr⟩ := exists_flow (N := N) hne (fun e => (hC e).le) hw
  let P : AddSubmonoid ((E → ℝ) × (J → ℝ)) :=
    { carrier := {x | ∃ (u : E → ℕ) (v : J → ℕ), Ach N S 2 u v ∧
        (∀ e, x.1 e = u e) ∧ ∀ j, x.2 j = v j}
      zero_mem' := ⟨0, 0, Ach.zero, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨u, v, h1, h2, h3⟩ ⟨u', v', h1', h2', h3'⟩
        refine ⟨u + u', v + v', h1.add h1', fun e => ?_, fun j => ?_⟩
        · show x.1 e + y.1 e = _
          rw [h2, h2']; simp
        · show x.2 j + y.2 j = _
          rw [h3, h3']; simp }
  rcases separate P (C := C) (w := w) (r := r) hC with
    ⟨p, ⟨u, v, ⟨Q, hQ⟩, h2, h3⟩, T, hT, r', hr', h4, h5⟩ | ⟨a, b, ha, hb, hb', h1, h2⟩
  · left
    refine ⟨r', ⟨2, v, Q, T, le_refl _, hT, fun e => ?_, fun j => ?_⟩,
      fun r'' h => lt_of_le_of_lt (hr.2 h) hr'⟩
    · rw [hQ, ← h2]; exact h4 e
    · rw [← h3]; exact h5 j
  · right
    have hno : ∀ u v, Ach N S 2 u v → ¬ Improves u v a b := by
      intro u v h
      unfold Improves
      push Not
      exact h1 (fun e => u e, fun j => v j) ⟨u, v, h, fun _ => rfl, fun _ => rfl⟩
    have hval : IsValid N S a b := by
      rw [isValid_iff]
      refine ⟨ha, hb, fun j p hp => ?_⟩
      have := h1 (fun e => load p e, fun j' => if j = j' then 1 else 0)
        ⟨load p, _, Ach.path hp.1, fun _ => rfl, fun j' => by push_cast; rfl⟩
      rw [len_eq]
      simpa using this
    have htight : ∑ e, a e * C e = ∑ j, b j * (r * w j) := by
      refine le_antisymm ?_ ((isValid_iff.mp hval) |> fun h => hr.1.weighted h.1 h.2.1 h.2.2)
      refine h2.trans (le_of_eq ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact ⟨a, b, ⟨hval, hb', r, hr, htight⟩, fun q u v hq h => not_improves_of_two hno hq h⟩

/-! ### Part (a) -/

/-- A protocol that improves every tight inequality beats routing when it is combined with
paths. -/
theorem beats_of_improves [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j) {u : E → ℕ} {v : J → ℕ}
    {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ} (hw : ∀ j, 0 < w j)
    (h : ∀ a b, IsTight N S C w a b → Improves u v a b) : Beats N S u v C w := by
  rcases beats_or (N := N) hne u v hC hw with h' | ⟨a, b, h1, h2⟩
  · exact h'
  · exact absurd (h a b h1) h2

/-- Coding beats routing if and only if one finite protocol improves every tight inequality. -/
theorem gain_iff [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j)
    {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ} (hw : ∀ j, 0 < w j) :
    Gain N S C w ↔ ∃ q u v, 2 ≤ q ∧ Ach N S q u v ∧
      ∀ a b, IsTight N S C w a b → Improves u v a b := by
  constructor
  · rintro ⟨r', ⟨q, v, P, T, hq, hT, h1, h2⟩, h3⟩
    refine ⟨q, fun e => P.count e, v, hq, ⟨P, fun _ => rfl⟩, ?_⟩
    rintro a b ⟨⟨ha, hb, _⟩, ⟨j0, hj0⟩, r, hr, ht⟩
    have hlt : r < r' := h3 r hr.1
    unfold Improves
    calc ∑ e, a e * (P.count e : ℝ) ≤ ∑ e, a e * (T * C e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) (ha e)
      _ = T * ∑ e, a e * C e := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j, b j * (T * (r * w j)) := by
          rw [ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ < ∑ j, b j * (T * (r' * w j)) := by
          have hj : ∀ j, T * (r * w j) < T * (r' * w j) := fun j =>
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hw j)) hT
          refine Finset.sum_lt_sum
            (fun j _ => mul_le_mul_of_nonneg_left (hj j).le (hb j)) ⟨j0, mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_left (hj j0) (lt_of_le_of_ne (hb j0) (Ne.symm hj0))
      _ ≤ ∑ j, b j * (v j : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 j) (hb j)
  · rintro ⟨q, u, v, hq, hP, h⟩
    exact (beats_of_improves hne hC hw h).gain hq hP (fun j => (hw j).le)
      (exists_flow hne (fun e => (hC e).le) hw)

/-- The same protocol works at all capacities and demands at which no further inequality is
tight. -/
theorem beats_elsewhere [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j) {u : E → ℕ} {v : J → ℕ}
    {C C' : E → ℝ} {w w' : J → ℝ} (h : ∀ a b, IsTight N S C w a b → Improves u v a b)
    (hC' : ∀ e, 0 < C' e) (hw' : ∀ j, 0 < w' j)
    (hsub : ∀ a b, IsTight N S C' w' a b → IsTight N S C w a b) : Beats N S u v C' w' :=
  beats_of_improves hne hC' hw' fun a b hab => h a b (hsub a b hab)

/-! ### Part (b) -/

omit [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [Finite V] in
theorem sum_map_sub' {α : Type} (f g : α → ℝ) (l : List α) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [Finite V] in
theorem all_zero : ∀ (l : List ℝ), (∀ y ∈ l, 0 ≤ y) → l.sum ≤ 0 → ∀ y ∈ l, y = 0
  | [], _, _ => by simp
  | x :: l, h, hs => by
    have hx := h x List.mem_cons_self
    have hl : ∀ y ∈ l, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hn := List.sum_nonneg hl
    rw [List.sum_cons] at hs
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · linarith
    · exact all_zero l hl (by linarith) y hy

/-- If a routing attains equality in a valid inequality, then every path that carries traffic has
exactly the length that the inequality charges for its session. -/
theorem tight_paths {a : E → ℝ} {b : J → ℝ} (hval : IsValid N S a b) {C : E → ℝ} {z : J → ℝ}
    {R : List (Part V E J)} (h1 : Valid N S R) (h2 : ∀ j, z j ≤ served R j)
    (h3 : ∀ e, used R e ≤ C e) (heq : ∑ e, a e * C e ≤ ∑ j, b j * z j) :
    ∀ x ∈ R, (len a x.path - b x.sess) * x.amount = 0 := by
  obtain ⟨ha, hb, hlen⟩ := isValid_iff.mp hval
  have hsum : (R.map fun x => (len a x.path - b x.sess) * x.amount).sum ≤ 0 := by
    have e1 : (R.map fun x => (len a x.path - b x.sess) * x.amount).sum =
        (R.map fun x => len a x.path * x.amount).sum - (R.map fun x => b x.sess * x.amount).sum := by
      rw [← sum_map_sub']
      congr 1; exact List.map_congr_left fun _ _ => by ring
    rw [e1, ← used_sum, ← served_sum]
    have e2 : ∑ e, a e * used R e ≤ ∑ e, a e * C e :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h3 e) (ha e)
    have e3 : ∑ j, b j * z j ≤ ∑ j, b j * served R j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 j) (hb j)
    linarith
  have hnn : ∀ y ∈ R.map (fun x => (len a x.path - b x.sess) * x.amount), 0 ≤ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (sub_nonneg.mpr (hlen _ _ (h1 x hx).2)) (h1 x hx).1
  intro x hx
  exact all_zero _ hnn hsum _ (List.mem_map_of_mem hx)

/-- Positive demands force every coefficient of a tight inequality to equal
the corresponding shortest-path distance, even if a protocol improves it. -/
theorem IsTight.shortest {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ} (hw : ∀ j, 0 < w j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j)) {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight N S C w a b) :
    ∀ j, IsLeast {x | ∃ p, N.IsPath (S.src j) p (S.dst j) ∧ len a p = x} (b j) := by
  obtain ⟨hval, _, r, hr, heq⟩ := ht
  obtain ⟨_, _, hlen⟩ := isValid_iff.mp hval
  have hrpos : 0 < r := by
    obtain ⟨r0, h1, h2⟩ := exists_pos_rate hcon hC hw
    exact lt_of_lt_of_le h1 (hr.2 h2)
  have hleast : ∀ j, IsLeast {x | ∃ p, N.IsPath (S.src j) p (S.dst j) ∧ len a p = x} (b j) := by
    intro j
    refine ⟨?_, by rintro _ ⟨p, hp, rfl⟩; exact hlen j p hp⟩
    obtain ⟨R, h1, h2, h3⟩ := hr.1
    have hz := tight_paths hval h1 h2 h3 heq.le
    by_contra hcontra
    have : served R j = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      by_cases hj : x.sess = j
      · subst hj
        simp only [ite_true]
        rcases mul_eq_zero.mp (hz x hx) with h | h
        · exact absurd ⟨x.path, (h1 x hx).2, by linarith⟩ hcontra
        · exact h
      · simp [hj]
    have h4 := h2 j
    rw [this] at h4
    have := mul_pos hrpos (hw j)
    linarith
  exact hleast

/-- A tight inequality that no protocol improves is a weighted distance bound. It gives the exact
value of both rates. -/
theorem tie {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ} (hw : ∀ j, 0 < w j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j)) {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight N S C w a b) (hno : ∀ q u v, 2 ≤ q → Ach N S q u v → ¬ Improves u v a b) :
    (∀ j, IsLeast {x | ∃ p, N.IsPath (S.src j) p (S.dst j) ∧ len a p = x} (b j)) ∧
    ∃ r, IsGreatest {r | RouteRate N S C w r} r ∧ IsLUB {r | CodeRate N S C w r} r ∧
      0 < ∑ j, w j * N.dist a (S.src j) (S.dst j) ∧
      r = (∑ e, a e * C e) / ∑ j, w j * N.dist a (S.src j) (S.dst j) := by
  have hleast := ht.shortest hC hw hcon
  obtain ⟨hval, ⟨j0, hj0⟩, r, hr, heq⟩ := ht
  obtain ⟨ha, hb, _⟩ := isValid_iff.mp hval
  have hdist : ∀ j, N.dist a (S.src j) (S.dst j) = b j := fun j => (hleast j).csInf_eq
  refine ⟨hleast, r, hr, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r' hr'
    have h1 := CodeRate.weighted ha hb (fun u v h => hno 2 u v (le_refl _) h) hr'
    rw [heq] at h1
    by_contra hlt
    push Not at hlt
    have : ∑ j, b j * (r * w j) < ∑ j, b j * (r' * w j) := by
      refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlt.le (hw j).le) (hb j)) ⟨j0, mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hw j0))
        (lt_of_le_of_ne (hb j0) (Ne.symm hj0))
    linarith
  · intro x hx
    refine le_of_forall_lt fun r' hr' => ?_
    obtain ⟨m, hm1, hm2⟩ := exists_between hr'
    exact lt_of_lt_of_le hm1 (hx (RouteRate.code (fun j => (hw j).le) hr.1 hm2))
  all_goals
    have hpos : 0 < ∑ j, w j * N.dist a (S.src j) (S.dst j) := by
      simp only [hdist]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (hb j))
        ⟨j0, mem_univ _, mul_pos (hw j0) (lt_of_le_of_ne (hb j0) (Ne.symm hj0))⟩
  · exact hpos
  · rw [eq_div_iff hpos.ne', heq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hdist]; ring

/-- A polyhedral cone has finitely many faces: the zero set of a functional that is nonnegative on
the cone is cut out by some of the inequalities that define the cone. -/
theorem face {X I : Type} [AddCommGroup X] [Module ℝ X] [Finite I] (f : I → X →ₗ[ℝ] ℝ)
    (φ : X →ₗ[ℝ] ℝ) (hφ : ∀ x, (∀ i, 0 ≤ f i x) → 0 ≤ φ x) :
    ∃ A : Set I, ∀ x, (∀ i, 0 ≤ f i x) → (φ x = 0 ↔ ∀ i ∈ A, f i x = 0) := by
  classical
  cases nonempty_fintype I
  let A : Set I := {i | ∀ x, (∀ i, 0 ≤ f i x) → φ x = 0 → f i x = 0}
  refine ⟨A, fun x hx => ⟨fun h i hi => hi x hx h, fun h => ?_⟩⟩
  -- a point of the face that satisfies all other inequalities strictly
  have hwit : ∀ i, ∃ y, (∀ i, 0 ≤ f i y) ∧ φ y = 0 ∧ (i ∉ A → 0 < f i y) := by
    intro i
    by_cases hi : i ∈ A
    · exact ⟨0, by simp, by simp, fun h => absurd hi h⟩
    · have : ¬ ∀ x, (∀ i, 0 ≤ f i x) → φ x = 0 → f i x = 0 := hi
      push Not at this
      obtain ⟨y, h1, h2, h3⟩ := this
      exact ⟨y, h1, h2, fun _ => lt_of_le_of_ne (h1 i) (Ne.symm h3)⟩
  choose y hy1 hy2 hy3 using hwit
  let x0 := ∑ i, y i
  have h0 : ∀ i, i ∉ A → 0 < f i x0 := by
    intro i hi
    show 0 < f i (∑ k, y k)
    rw [map_sum]
    exact Finset.sum_pos' (fun k _ => hy1 k i) ⟨i, mem_univ _, hy3 i hi⟩
  have h0' : ∀ i, 0 ≤ f i x0 := by
    intro i
    show 0 ≤ f i (∑ k, y k)
    rw [map_sum]; exact Finset.sum_nonneg fun k _ => hy1 k i
  have hφ0 : φ x0 = 0 := by
    show φ (∑ k, y k) = 0
    rw [map_sum]; exact Finset.sum_eq_zero fun k _ => hy2 k
  have ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, i ∉ A → t * f i x < f i x0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ A
    · exact Filter.Eventually.of_forall fun t h => absurd hi h
    · have hc : Continuous fun t : ℝ => t * f i x := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const
        (by simpa using h0 i hi) : ∀ᶠ t in nhds (0 : ℝ), t * f i x < f i x0)] with t ht _
      exact ht
  obtain ⟨t, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  have ht : 0 < t := h2
  have := hφ (x0 - t • x) fun i => by
    rw [map_sub, map_smul, smul_eq_mul]
    by_cases hi : i ∈ A
    · rw [h i hi]; simpa using h0' i
    · linarith [h1 i hi]
  rw [map_sub, map_smul, hφ0, smul_eq_mul] at this
  have h3 := hφ x hx
  nlinarith

/-- Keep the certificate that no protocol improves the selected tight inequality.
Equality of the two rates alone would lose this information. -/
theorem finite_list_certificates [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j) :
    ∃ (Ps : Set (ℕ × (E → ℕ) × (J → ℕ))) (Ls : Set (E → ℝ)), Ps.Finite ∧ Ls.Finite ∧
      (∀ p ∈ Ps, 2 ≤ p.1 ∧ Ach N S p.1 p.2.1 p.2.2) ∧ (∀ l ∈ Ls, ∀ e, 0 ≤ l e) ∧
      ∀ (C : E → ℝ) (w : J → ℝ), (∀ e, 0 < C e) → (∀ j, 0 < w j) →
        (∃ p ∈ Ps, Beats N S p.2.1 p.2.2 C w) ∨
        ∃ l ∈ Ls, ∃ b, IsTight N S C w l b ∧
          ∀ q u v, 2 ≤ q → Ach N S q u v → ¬ Improves u v l b := by
  classical
  cases nonempty_fintype (Paths N S)
  let I := E ⊕ J ⊕ Paths N S
  -- the inequalities that define the cone of valid inequalities
  let f : I → ((E → ℝ) × (J → ℝ)) →ₗ[ℝ] ℝ := fun i => match i with
    | .inl e => (LinearMap.proj e).comp (LinearMap.fst ℝ (E → ℝ) (J → ℝ))
    | .inr (.inl j) => (LinearMap.proj j).comp (LinearMap.snd ℝ (E → ℝ) (J → ℝ))
    | .inr (.inr k) => (∑ e, (load k.1.2 e : ℝ) •
        (LinearMap.proj e).comp (LinearMap.fst ℝ (E → ℝ) (J → ℝ))) -
        (LinearMap.proj k.1.1).comp (LinearMap.snd ℝ (E → ℝ) (J → ℝ))
  have hf : ∀ x : ((E → ℝ) × (J → ℝ)), (∀ i, 0 ≤ f i x) ↔ IsValid N S x.1 x.2 := by
    intro x
    rw [isValid_iff]
    constructor
    · intro h
      refine ⟨fun e => h (.inl e), fun j => h (.inr (.inl j)), fun j p hp => ?_⟩
      have := h (.inr (.inr ⟨(j, p), hp⟩))
      simp only [f, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
        smul_eq_mul] at this
      unfold len
      linarith
    · rintro ⟨h1, h2, h3⟩ (e | j | ⟨⟨j, p⟩, hp⟩)
      · exact h1 e
      · exact h2 j
      · have := h3 j p hp
        simp only [f, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
          smul_eq_mul]
        unfold len at this
        linarith
  let F : Set I → ((E → ℝ) × (J → ℝ)) → Prop := fun A x =>
    IsValid N S x.1 x.2 ∧ (∃ j, x.2 j ≠ 0) ∧ ∀ i ∈ A, f i x = 0
  -- the tight inequalities at any point form one of the finitely many sets `F A`
  have hface : ∀ (C : E → ℝ) (w : J → ℝ), (∀ e, 0 < C e) → (∀ j, 0 < w j) →
      ∃ A, ∀ x : ((E → ℝ) × (J → ℝ)), IsTight N S C w x.1 x.2 ↔ F A x := by
    intro C w hC hw
    obtain ⟨r, hr⟩ := exists_flow (N := N) hne (fun e => (hC e).le) hw
    let φ : ((E → ℝ) × (J → ℝ)) →ₗ[ℝ] ℝ :=
      (∑ e, C e • (LinearMap.proj e).comp (LinearMap.fst ℝ (E → ℝ) (J → ℝ))) -
        ∑ j, (r * w j) • (LinearMap.proj j).comp (LinearMap.snd ℝ (E → ℝ) (J → ℝ))
    have hφ : ∀ x : ((E → ℝ) × (J → ℝ)), φ x = ∑ e, x.1 e * C e - ∑ j, x.2 j * (r * w j) := by
      intro x
      simp only [φ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
        smul_eq_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    obtain ⟨A, hA⟩ := face f φ (by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := isValid_iff.mp ((hf x).mp hx)
      rw [hφ]
      have := hr.1.weighted h1 h2 h3
      linarith)
    refine ⟨A, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2, r', hr', h3⟩
      obtain rfl := hr.unique hr'
      exact ⟨h1, h2, (hA x ((hf x).mpr h1)).mp (by rw [hφ]; linarith)⟩
    · rintro ⟨h1, h2, h3⟩
      have := (hA x ((hf x).mpr h1)).mpr h3
      rw [hφ] at this
      exact ⟨h1, h2, r, hr, by linarith⟩
  -- one protocol and one vector of lengths for every set
  let good : Set I → (ℕ × (E → ℕ) × (J → ℕ)) → Prop := fun A p =>
    2 ≤ p.1 ∧ Ach N S p.1 p.2.1 p.2.2 ∧ ∀ x, F A x → Improves p.2.1 p.2.2 x.1 x.2
  let bad : Set I → ((E → ℝ) × (J → ℝ)) → Prop := fun A x =>
    F A x ∧ ∀ q u v, 2 ≤ q → Ach N S q u v → ¬ Improves u v x.1 x.2
  let g : Set I → ℕ × (E → ℕ) × (J → ℕ) := fun A =>
    if h : ∃ p, good A p then h.choose else ⟨2, 0, 0⟩
  let l : Set I → E → ℝ := fun A => if h : ∃ x, bad A x then h.choose.1 else 0
  refine ⟨Set.range g, Set.range l, Set.finite_range g, Set.finite_range l, ?_, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    by_cases h : ∃ p, good A p
    · simp only [g, h, dite_true]
      exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp only [g, h, dite_false]
      exact ⟨le_refl _, Ach.zero⟩
  · rintro _ ⟨A, rfl⟩ e
    by_cases h : ∃ x, bad A x
    · simp only [l, h, dite_true]
      exact h.choose_spec.1.1.1 e
    · simp only [l, h, dite_false]; exact le_refl _
  · intro C w hC hw
    obtain ⟨A, hA⟩ := hface C w hC hw
    rcases gain_or (N := N) hne hC hw with h | ⟨a, b, h1, h2⟩
    · left
      obtain ⟨q, u, v, hq, hP, himp⟩ := (gain_iff hne hC hw).mp h
      have hg : ∃ p, good A p := ⟨(q, u, v), hq, hP, fun x hx => himp _ _ ((hA x).mpr hx)⟩
      refine ⟨g A, ⟨A, rfl⟩, beats_of_improves hne hC hw fun a b hab => ?_⟩
      simp only [g, hg, dite_true]
      exact hg.choose_spec.2.2 (a, b) ((hA (a, b)).mp hab)
    · right
      have hb : ∃ x, bad A x := ⟨(a, b), (hA (a, b)).mp h1, h2⟩
      refine ⟨l A, ⟨A, rfl⟩, ?_⟩
      simp only [l, hb, dite_true]
      exact ⟨hb.choose.2, (hA hb.choose).mpr hb.choose_spec.1, hb.choose_spec.2⟩

/-- Finitely many protocols and finitely many vectors of edge lengths settle the comparison for all
positive capacities and demands. -/
theorem finite_list [Nonempty J] (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j)) :
    ∃ (Ps : Set (ℕ × (E → ℕ) × (J → ℕ))) (Ls : Set (E → ℝ)), Ps.Finite ∧ Ls.Finite ∧
      (∀ p ∈ Ps, 2 ≤ p.1 ∧ Ach N S p.1 p.2.1 p.2.2) ∧ (∀ l ∈ Ls, ∀ e, 0 ≤ l e) ∧
      ∀ (C : E → ℝ) (w : J → ℝ), (∀ e, 0 < C e) → (∀ j, 0 < w j) →
        (∃ p ∈ Ps, Beats N S p.2.1 p.2.2 C w) ∨
        ∃ l ∈ Ls, ∃ r, IsGreatest {r | RouteRate N S C w r} r ∧ IsLUB {r | CodeRate N S C w r} r ∧
          0 < ∑ j, w j * N.dist l (S.src j) (S.dst j) ∧
          r = (∑ e, l e * C e) / ∑ j, w j * N.dist l (S.src j) (S.dst j) := by
  obtain ⟨Ps, Ls, hP, hL, hp, hl, hall⟩ := finite_list_certificates (N := N) hne
  refine ⟨Ps, Ls, hP, hL, hp, hl, fun C w hC hw => ?_⟩
  rcases hall C w hC hw with h | ⟨l, hm, b, ht, hno⟩
  · exact Or.inl h
  · exact Or.inr ⟨l, hm, (tie hC hw hcon ht hno).2⟩

end

end PlanarGap
