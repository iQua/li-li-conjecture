import PlanarGap.Mix

/-!
# Codes that run in rounds

`Code.InRounds P c T` says that the code runs for `T` rounds and sends at most `c e` symbols over
the edge `e` in each round, counting both directions.

* `Code.pipeline`: a code with `s` stages that fits into the capacities is repeated `n` times
  within `n + s - 1` rounds.
* `roundRate_of_codeRate`: the definition of `CodeRate`, which only counts transmissions, gives the
  same supremum as codes that run in rounds.
-/

open Finset

namespace PlanarGap

variable {V E J : Type} {N : Net V E} {S : Sess V J}

namespace Code

/-- The code takes `T` rounds and uses each edge at most `c e` times per round. -/
def InRounds [DecidableEq E] {A : Type} {v : J → ℕ} (P : Code N S A v) (c : E → ℕ) (T : ℕ) :
    Prop :=
  (∀ i, P.time i < T) ∧
    ∀ e t, (univ.filter fun i => P.edge i = e ∧ P.time i = t).card ≤ c e

/-- `n` copies of a code. Copy `b` is started in round `L * b`, and transmission `i` of a copy
uses round `L * time i + slot i` of that copy, where `slot i < L`. -/
def repeated {A : Type} {v : J → ℕ} (P : Code N S A v) (n L : ℕ) (slot : P.ι → ℕ)
    (hs : ∀ i, slot i < L) : Code N S A (fun j => v j * n) where
  ι := P.ι × Fin n
  fin := inferInstance
  edge := fun i => P.edge i.1
  tx := fun i => P.tx i.1
  rx := fun i => P.rx i.1
  joins := fun i => P.joins i.1
  time := fun i => L * (P.time i.1 + i.2) + slot i.1
  val := fun i x => P.val i.1 fun m => x ⟨m.1, finProdFinEquiv (m.2, i.2)⟩
  causal := by
    rintro ⟨i, b⟩ x y hx hk
    refine P.causal i _ _ (fun m hm => hx ⟨m.1, _⟩ hm) (fun k h1 h2 => hk (k, b) h1 ?_)
    show L * (P.time k + b) + slot k < L * (P.time i + b) + slot i
    have h3 : L * (P.time k + b + 1) ≤ L * (P.time i + b) := Nat.mul_le_mul_left _ (by omega)
    have h4 := hs k
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  decode := by
    rintro ⟨j, l⟩ x y hx hk
    obtain ⟨⟨l1, b⟩, rfl⟩ := finProdFinEquiv.surjective l
    exact P.decode ⟨j, l1⟩ (fun m => x ⟨m.1, finProdFinEquiv (m.2, b)⟩)
      (fun m => y ⟨m.1, finProdFinEquiv (m.2, b)⟩)
      (fun m hm => hx ⟨m.1, _⟩ hm) (fun k h => hk (k, b) h)

theorem repeated_linear {F : Type} [Field F] {v : J → ℕ} {P : Code N S F v} (hP : P.IsLinear)
    (n L : ℕ) (slot : P.ι → ℕ) (hs : ∀ i, slot i < L) : (P.repeated n L slot hs).IsLinear := by
  rintro ⟨i, b⟩
  obtain ⟨L, hL⟩ := hP i
  exact ⟨L.comp (LinearMap.funLeft F F fun m => ⟨m.1, finProdFinEquiv (m.2, b)⟩), fun x => hL _⟩

theorem repeated_inRounds [DecidableEq E] {A : Type} {v : J → ℕ} (P : Code N S A v) (n L : ℕ)
    (slot : P.ι → ℕ) (hs : ∀ i, slot i < L) {c : E → ℕ} {s : ℕ} (hT : ∀ i, P.time i < s)
    (hc : ∀ e t, (univ.filter fun i => P.edge i = e ∧ slot i = t).card ≤ c e) :
    (P.repeated n L slot hs).InRounds c (L * (n + s - 1)) := by
  classical
  constructor
  · rintro ⟨i, b⟩
    show L * (P.time i + b) + slot i < _
    have h3 : L * (P.time i + b + 1) ≤ L * (n + s - 1) :=
      Nat.mul_le_mul_left _ (by have := hT i; have := b.2; omega)
    have h4 := hs i
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  · intro e t
    refine le_trans ?_ (hc e (t % L))
    refine Finset.card_le_card_of_injOn (fun i => i.1) ?_ ?_
    · rintro ⟨i, b⟩ hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [← hi.2]
      show slot i = (L * (P.time i + b) + slot i) % L
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hs i)]
    · rintro ⟨i, b⟩ hi ⟨i', b'⟩ hi' h
      simp only [coe_filter, mem_univ, true_and] at hi hi'
      have h : i = i' := h
      subst h
      have e1 : L * (P.time i + b) + slot i = L * (P.time i + b') + slot i := hi.2.trans hi'.2.symm
      have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (hs i)
      have : P.time i + (b : ℕ) = P.time i + b' := Nat.eq_of_mul_eq_mul_left hL (by omega)
      have : b = b' := Fin.ext (by omega)
      rw [this]

/-- Pipelining: a code with `s` stages that fits into the capacities is repeated `n` times in
`n + s - 1` rounds. -/
def pipeline {A : Type} {v : J → ℕ} (P : Code N S A v) (n : ℕ) : Code N S A (fun j => v j * n) :=
  P.repeated n 1 (fun _ => 0) (fun _ => Nat.one_pos)

theorem pipeline_inRounds [DecidableEq E] {A : Type} {v : J → ℕ} (P : Code N S A v) (n : ℕ)
    {c : E → ℕ} {s : ℕ} (hT : ∀ i, P.time i < s) (hc : ∀ e, P.count e ≤ c e) :
    (P.pipeline n).InRounds c (n + s - 1) := by
  have := P.repeated_inRounds n 1 (fun _ => 0) (fun _ => Nat.one_pos) (c := c) hT ?_
  · rwa [Nat.one_mul] at this
  · intro e t
    refine le_trans (Finset.card_le_card ?_) (hc e)
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.1

theorem count_le_of_inRounds [DecidableEq E] {A : Type} {v : J → ℕ} {P : Code N S A v}
    {c : E → ℕ} {T : ℕ} (h : P.InRounds c T) (e : E) : P.count e ≤ T * c e := by
  unfold count
  rw [Finset.card_eq_sum_card_fiberwise (f := P.time) (t := range T)
    (by intro i _; simpa using h.1 i)]
  calc _ ≤ ∑ _t ∈ range T, c e := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.filter_filter]
        exact h.2 e t
    _ = T * c e := by simp

end Code

/-- Coding rates with rounds: a code that runs for `T` rounds, with at most `c e` transmissions
over the edge `e` in each round, delivers at least `T * r * w j` symbols to every session. -/
def RoundRate [DecidableEq E] (N : Net V E) (S : Sess V J) (c : E → ℕ) (w : J → ℝ) (r : ℝ) :
    Prop :=
  ∃ (q : ℕ) (v : J → ℕ) (P : Code N S (Fin q) v) (T : ℕ), 2 ≤ q ∧ 0 < T ∧ P.InRounds c T ∧
    ∀ j, T * (r * w j) ≤ v j

theorem RoundRate.codeRate [DecidableEq E] {c : E → ℕ} {w : J → ℝ} {r : ℝ}
    (h : RoundRate N S c w r) : CodeRate N S (fun e => c e) w r := by
  obtain ⟨q, v, P, T, hq, hT, hR, hv⟩ := h
  exact ⟨q, v, P, T, hq, by exact_mod_cast hT,
    fun e => by
      have := Code.count_le_of_inRounds hR e
      show (P.count e : ℝ) ≤ T * c e
      exact_mod_cast this, hv⟩

/-- Frames: a code that uses each edge at most `L * c e` times and delivers `L * ρ * w j` symbols is
repeated in frames of `L` rounds. This gives every rate below `ρ`. -/
theorem Code.frames [DecidableEq E] [Finite J] {A : Type} {v : J → ℕ} (Q : Code N S A v)
    {c : E → ℕ} {w : J → ℝ} {ρ r' : ℝ} {L : ℕ} (hLn : 0 < L) (hQ1 : ∀ e, Q.count e ≤ c e * L)
    (hw : ∀ j, 0 ≤ w j) (hQ2 : ∀ j, (L : ℝ) * (ρ * w j) ≤ v j) (hr : 0 ≤ r') (hρ1 : r' < ρ) :
    ∃ (n T : ℕ) (slot : Q.ι → ℕ) (hs : ∀ i, slot i < L), 0 < T ∧
      (Q.repeated n L slot hs).InRounds c T ∧ ∀ j, T * (r' * w j) ≤ ((v j * n : ℕ) : ℝ) := by
  classical
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hLn
  -- slots inside a frame
  let rank : ∀ e, {i // Q.edge i = e} ≃ Fin (Q.count e) := fun e =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; rfl)
  let slot : Q.ι → ℕ := fun i => (rank (Q.edge i) ⟨i, rfl⟩ : ℕ) % L
  have hs : ∀ i, slot i < L := fun i => Nat.mod_lt _ hLn
  have hslot : ∀ e t, (univ.filter fun i => Q.edge i = e ∧ slot i = t).card ≤ c e := by
    intro e t
    have : (univ.filter fun i => Q.edge i = e ∧ slot i = t).card ≤ (range (c e)).card := by
      refine Finset.card_le_card_of_injOn
        (fun i => if h : Q.edge i = e then (rank e ⟨i, h⟩ : ℕ) / L else 0) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [hi.1, dite_true, coe_range, Set.mem_Iio]
        exact Nat.div_lt_of_lt_mul (by
          have := (rank e ⟨i, hi.1⟩).2
          have := hQ1 e
          rw [Nat.mul_comm]; omega)
      · intro i hi k hk h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hk
        obtain ⟨rfl, h1⟩ := hi
        obtain ⟨h2, h3⟩ := hk
        simp only [h2, dite_true] at h
        have h3' : (rank (Q.edge i) ⟨k, h2⟩ : ℕ) % L = t := by
          rw [← h3]
          show _ = (rank (Q.edge k) ⟨k, rfl⟩ : ℕ) % L
          congr 1
          have : ∀ e' (h' : Q.edge k = e'), (rank e' ⟨k, h'⟩ : ℕ) = rank (Q.edge k) ⟨k, rfl⟩ := by
            rintro _ rfl; rfl
          exact this _ h2
        have h4 : (rank (Q.edge i) ⟨i, rfl⟩ : ℕ) = rank (Q.edge i) ⟨k, h2⟩ := by
          rw [← Nat.div_add_mod (rank (Q.edge i) ⟨i, rfl⟩ : ℕ) L,
            ← Nat.div_add_mod (rank (Q.edge i) ⟨k, h2⟩ : ℕ) L, h, h3']
          congr 1
        exact congrArg Subtype.val ((rank (Q.edge i)).injective (Fin.ext h4))
    simpa using this
  -- repeat often enough
  obtain ⟨s, hs0, hT'⟩ : ∃ s, 0 < s ∧ ∀ i, Q.time i < s :=
    ⟨univ.sup Q.time + 1, Nat.succ_pos _, fun i => Nat.lt_succ_of_le (Finset.le_sup (f := Q.time) (mem_univ i))⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (r' * s / (ρ - r'))
  have hd : 0 < ρ - r' := by linarith
  have hn' : r' * s < n * (ρ - r') := by rwa [div_lt_iff₀ hd] at hn
  have hnpos : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    have : 0 ≤ r' * s := by positivity
    simp at hn'; linarith
  refine ⟨n, L * (n + s - 1), slot, hs, Nat.mul_pos hLn (by omega),
    Q.repeated_inRounds n L slot hs hT' hslot, ?_⟩
  intro j
  have h1 := mul_le_mul_of_nonneg_left (hQ2 j) (Nat.cast_nonneg (α := ℝ) n)
  have h2 : ((L * (n + s - 1) : ℕ) : ℝ) ≤ L * (n + s) := by
    have : L * (n + s - 1) ≤ L * (n + s) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have h3 : 0 ≤ r' * w j := mul_nonneg hr (hw j)
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 : (L : ℝ) * ((n + s) * r') * w j ≤ L * (n * ρ) * w j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hLpos.le) (hw j)
  push_cast [Nat.cast_mul] at h1 ⊢
  push_cast at h4
  nlinarith

/-- Rates in rounds for members of a family of protocols. -/
theorem Family.scaled [DecidableEq E] [DecidableEq J] {Pr : (E → ℕ) → (J → ℕ) → Prop}
    (H : Family N S Pr) {c : E → ℕ} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {u : E → ℕ} {v : J → ℕ} {T r ρ : ℝ}
    (hP : Pr u v) (hT : 0 < T) (hC : ∀ e, (u e : ℝ) ≤ T * c e) (hv : ∀ j, T * (r * w j) ≤ v j)
    (hρ : 0 < ρ) (hρ2 : ρ < r) :
    ∃ (M L : ℕ), 0 < L ∧ Pr (M • u) (M • v) ∧ (∀ e, (M • u) e ≤ c e * L) ∧
      ∀ j, (L : ℝ) * (ρ * w j) ≤ (M • v) j := by
  -- choose `M` with `⌈M T⌉ ρ ≤ M T r`
  obtain ⟨M, hM⟩ := exists_nat_gt (ρ / (T * (r - ρ)))
  have hpos : 0 < T * (r - ρ) := mul_pos hT (by linarith)
  have hMpos : 0 < (M : ℝ) := lt_trans (div_pos hρ hpos) hM
  have hM' : ρ < M * (T * (r - ρ)) := by rwa [div_lt_iff₀ hpos] at hM
  set L : ℕ := ⌈(M : ℝ) * T⌉₊ with hL
  have hL1 : (M : ℝ) * T ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) < M * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLpos : 0 < (L : ℝ) := lt_of_lt_of_le (by positivity) hL1
  refine ⟨M, L, by exact_mod_cast hLpos, H.smul hP M, fun e => ?_, fun j => ?_⟩
  · have : (((M • u) e : ℕ) : ℝ) ≤ c e * L := by
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      have h1 := mul_le_mul_of_nonneg_left (hC e) hMpos.le
      have h2 := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg (α := ℝ) (c e))
      nlinarith
    exact_mod_cast this
  · simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    have h1 := mul_le_mul_of_nonneg_left (hv j) hMpos.le
    have h2 : (L : ℝ) * ρ ≤ M * T * r := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (hw j)
    nlinarith

/-- Every rate below a coding rate is achieved by a code that runs in rounds. -/
theorem roundRate_of_codeRate [DecidableEq E] [Finite J] {c : E → ℕ} {w : J → ℝ} {r r' : ℝ}
    (hw : ∀ j, 0 ≤ w j) (h : CodeRate N S (fun e => c e) w r) (hr : 0 ≤ r') (hlt : r' < r) :
    RoundRate N S c w r' := by
  classical
  obtain ⟨q, v, P, T, hq, hT, hC, hv⟩ := h
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hlt
  obtain ⟨M, L, hL, ⟨Q, hQ⟩, h1, h2⟩ := (ach_family q).scaled hw
    (show Ach N S q (fun e => P.count e) v from ⟨P, fun _ => rfl⟩) hT hC hv
    (lt_of_le_of_lt hr hρ1) hρ2
  obtain ⟨n, T', slot, hs, h3, h4, h5⟩ :=
    Q.frames hL (fun e => by rw [hQ]; exact h1 e) hw h2 hr hρ1
  exact ⟨q, _, Q.repeated n L slot hs, T', hq, h3, h4, h5⟩

/-- A linear code over `F` that runs in rounds has rate `r`. -/
def LinRate [DecidableEq E] (N : Net V E) (S : Sess V J) (F : Type) [Field F] (c : E → ℕ)
    (w : J → ℝ) (r : ℝ) : Prop :=
  ∃ (v : J → ℕ) (P : Code N S F v) (T : ℕ), P.IsLinear ∧ 0 < T ∧ P.InRounds c T ∧
    ∀ j, T * (r * w j) ≤ v j

/-- Linear codes over `F` together with paths, in rounds. -/
theorem LinAch.mix [DecidableEq E] [DecidableEq J] [Finite J] {F : Type} [Field F] {u : E → ℕ}
    {v : J → ℕ} (hP : LinAch N S F u v) {lam : ℝ} (hl : 0 ≤ lam) {R : List (Part V E J)}
    (hR : Valid N S R) {c : E → ℕ} {w : J → ℝ} {r r' : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hC : ∀ e, lam * u e + used R e ≤ c e) (hv : ∀ j, r * w j ≤ lam * v j + served R j)
    (hr : 0 ≤ r') (hlt : r' < r) : LinRate N S F c w r' := by
  obtain ⟨s, h1, h2⟩ := exists_between hlt
  obtain ⟨ρ, h3, h4⟩ := exists_between h1
  obtain ⟨U, W, T, h5, hT, h6, h7⟩ := (linAch_family F).mix hP hl hR hw hC hv h2
  obtain ⟨M, L, hL, ⟨Q, hQl, hQ⟩, h8, h9⟩ := (linAch_family F).scaled hw h5 hT h6 h7
    (lt_of_le_of_lt hr h3) h4
  obtain ⟨n, T', slot, hs, h10, h11, h12⟩ :=
    Q.frames hL (fun e => by rw [hQ]; exact h8 e) hw h9 hr h3
  exact ⟨_, Q.repeated n L slot hs, T', Code.repeated_linear hQl n L slot hs, h10, h11, h12⟩

/-- For integral capacities, the gain is the same for codes that run in rounds. -/
theorem gain_rounds [DecidableEq E] [DecidableEq J] [Finite J] {c : E → ℕ} {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) {f : ℝ} (hf : IsGreatest {r | RouteRate N S (fun e => c e) w r} f)
    (h0 : 0 ≤ f) : Gain N S (fun e => c e) w ↔ ∃ r, RoundRate N S c w r ∧ f < r := by
  constructor
  · rintro ⟨r, h1, h2⟩
    obtain ⟨m, h3, h4⟩ := exists_between (h2 f hf.1)
    exact ⟨m, roundRate_of_codeRate hw h1 (h0.trans h3.le) h4, h3⟩
  · rintro ⟨r, h1, h2⟩
    exact ⟨r, h1.codeRate, fun r' hr' => lt_of_le_of_lt (hf.2 hr') h2⟩

end PlanarGap
