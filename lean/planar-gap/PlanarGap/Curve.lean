import PlanarGap.Combine

/-!
# Rates as a function of one capacity

The network with 29 vertices and its version with 27 vertices have the same bounds and the same
kinds of routings. `Curve` collects these facts, and this file derives the rates from them.
-/

open Finset

namespace PlanarGap

variable {V E : Type} [DecidableEq E]

/-- The capacities `cap`, except that the edge `o` has capacity `c`. -/
def withCap (cap : E → ℕ) (o : E) (c : ℝ) (e : E) : ℝ := if e = o then c else cap e

theorem withCap_38 {cap : E → ℕ} {o : E} (h38 : cap o = 38) :
    withCap cap o 38 = fun e => (cap e : ℝ) := by
  funext e
  unfold withCap
  split_ifs with h
  · subst h; rw [h38]; norm_num
  · rfl

theorem sum_withCap [Fintype E] (cap : E → ℕ) (o : E) (X : E → Prop) [DecidablePred X] (hX : X o)
    (c : ℝ) : ∑ e with X e, withCap cap o c e = ((∑ e with X e ∧ e ≠ o, cap e : ℕ) : ℝ) + c := by
  have e1 : (univ.filter fun e => X e) = insert o (univ.filter fun e => X e ∧ e ≠ o) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases h : e = o
    · subst h; simp [hX]
    · simp [h]
  rw [e1, Finset.sum_insert (by simp)]
  have e2 : ∑ e with X e ∧ e ≠ o, withCap cap o c e =
      ((∑ e with X e ∧ e ≠ o, cap e : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [mem_filter, mem_univ, true_and] at he
    simp [withCap, he.2]
  rw [e2]
  simp [withCap]; ring

theorem withCap_comb {cap : E → ℕ} {o : E} {a b α β c : ℝ} (h1 : α + β = 1)
    (h2 : α * a + β * b ≤ c) (e : E) :
    α * withCap cap o a e + β * withCap cap o b e ≤ withCap cap o c e := by
  unfold withCap
  split_ifs
  · exact h2
  · rw [← add_mul, h1, one_mul]

variable {N : Net V E} {S : Sess V (Fin 60)} {cap : E → ℕ} {o : E}

/-- Check a routing table for unit demands and capacity `a / b` on `o`: rate `p / q`. -/
theorem route_of_table {D a b p q : ℕ} (hD : 0 < D) (hb : 0 < b) (hq : 0 < q)
    (l : Table V E (Fin 60)) (h1 : ∀ y ∈ l, N.IsPath (S.src y.1) y.2.1 (S.dst y.1))
    (h2 : ∀ e, usedN l e * b ≤ D * (if e = o then a else cap e * b))
    (h3 : ∀ j, D * p ≤ servedN l j * q) :
    Carries N S (ofTable D l) (withCap cap o (a / b)) (fun j => p / q * (1 : Fin 60 → ℝ) j) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine carries_ofTable hD h1 (fun e => ?_) (fun j => ?_)
  · have h : (usedN l e : ℝ) * b ≤ D * (if e = o then a else cap e * b : ℕ) := by
      exact_mod_cast h2 e
    refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) hb'
    unfold withCap
    split_ifs
    · field_simp
    · push_cast; ring
  · have h : (D : ℝ) * p ≤ servedN l j * q := by exact_mod_cast h3 j
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) hq'
    simp only [Pi.one_apply]
    field_simp

/-- Time sharing between two capacities. -/
theorem route_comb {a b c r s t : ℝ} (hab : a < b) (h1 : a ≤ c) (h2 : c ≤ b)
    (ha : RouteRate N S (withCap cap o a) 1 r) (hb : RouteRate N S (withCap cap o b) 1 s)
    (ht : t * (b - a) = r * (b - c) + s * (c - a)) : RouteRate N S (withCap cap o c) 1 t := by
  have hd : 0 < b - a := by linarith
  refine Routable.comb ha hb (α := (b - c) / (b - a)) (β := (c - a) / (b - a))
    (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le)
    (withCap_comb (by field_simp; ring) (le_of_eq (by field_simp; ring))) (fun j => le_of_eq ?_)
  simp only [Pi.one_apply, mul_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd.ne']
  linarith

/-- The facts that determine the rates: two cuts, the distance bound, three routings and the code. -/
structure Curve (N : Net V E) (S : Sess V (Fin 60)) (cap : E → ℕ) (o : E) : Prop where
  big : ∀ c r, CodeRate N S (withCap cap o c) 1 r → r ≤ (24 + c) / 60
  one : ∀ c r, CodeRate N S (withCap cap o c) 1 r → r ≤ 1
  dist : ∀ c r, RouteRate N S (withCap cap o c) 1 r → r ≤ (189 + c) / 228
  zero : RouteRate N S (withCap cap o 0) 1 (2 / 5)
  low : RouteRate N S (withCap cap o (489 / 14)) 1 (55 / 56)
  top : RouteRate N S (withCap cap o 39) 1 1
  code : Ach N S 2 cap fun _ => 1
  cap38 : cap o = 38

namespace Curve

variable (K : Curve N S cap o)
include K

/-- The best routing rate for every capacity `c`. -/
theorem flow {c : ℝ} (hc : 0 ≤ c) : IsGreatest {r | RouteRate N S (withCap cap o c) 1 r}
      (min (min ((24 + c) / 60) ((189 + c) / 228)) 1) := by
  constructor
  · show RouteRate N S (withCap cap o c) 1 _
    rcases le_total c (489 / 14) with h | h
    · have e : min (min ((24 + c) / 60) ((189 + c) / 228)) 1 = (24 + c) / 60 := by
        rw [min_eq_left (a := (24 + c) / 60) (by rw [div_le_div_iff₀] <;> linarith),
          min_eq_left (by rw [div_le_one] <;> linarith)]
      rw [e]
      exact route_comb (by norm_num) hc h K.zero K.low (by ring)
    · have e1 : min ((24 + c) / 60) ((189 + c) / 228) = (189 + c) / 228 :=
        min_eq_right (by rw [div_le_div_iff₀] <;> linarith)
      rcases le_total c 39 with h' | h'
      · rw [e1, min_eq_left (by rw [div_le_one] <;> linarith)]
        exact route_comb (by norm_num) h h' K.low K.top (by ring)
      · rw [e1, min_eq_right (by rw [le_div_iff₀] <;> linarith)]
        refine Routable.mono K.top (fun e => ?_) (fun j => le_refl _)
        unfold withCap
        split_ifs
        · exact h'
        · exact le_refl _
  · intro r hr
    have hw : ∀ j : Fin 60, 0 ≤ (1 : Fin 60 → ℝ) j := fun _ => zero_le_one
    exact le_min (le_min (RouteRate.le_of_code hw hr (K.big c)) (K.dist c r hr))
      (RouteRate.le_of_code hw hr (K.one c))

/-- The code has rate one for `c ≥ 38`. -/
theorem code_rate_one {c : ℝ} (hc : 38 ≤ c) : CodeRate N S (withCap cap o c) 1 1 := by
  obtain ⟨P, hP⟩ := K.code
  refine ⟨2, _, P, 1, le_refl _, one_pos, fun e => ?_, fun j => by simp⟩
  rw [hP, one_mul]
  unfold withCap
  split_ifs with h
  · subst h
    rw [K.cap38]; exact_mod_cast hc
  · exact le_refl _

/-- The code together with paths, between the critical capacity and 38. -/
theorem code_between {c r : ℝ} (h1 : 489 / 14 ≤ c) (h2 : c ≤ 38)
    (hr : r < 1 - (38 - c) / 172) : CodeRate N S (withCap cap o c) 1 r := by
  obtain ⟨R, hR, hz, hC⟩ := K.low
  have hl : 0 ≤ (c - 489 / 14) / (43 / 14) := div_nonneg (by linarith) (by norm_num)
  have hm : 0 ≤ (38 - c) / (43 / 14) := div_nonneg (by linarith) (by norm_num)
  refine mix (q := 2) (le_refl _) K.code (lam := (c - 489 / 14) / (43 / 14)) hl
    (R := times ((38 - c) / (43 / 14)) R) (Valid.times hm hR) (r := 1 - (38 - c) / 172)
    (fun _ => zero_le_one) (fun e => ?_) (fun j => ?_) hr
  · rw [used_times]
    have h3 := mul_le_mul_of_nonneg_left (hC e) hm
    refine le_trans (add_le_add_right h3 _) ?_
    have e1 : (cap e : ℝ) = withCap cap o 38 e := by rw [withCap_38 K.cap38]
    rw [e1]
    exact withCap_comb (by field_simp; ring) (le_of_eq (by field_simp; ring)) e
  · rw [served_times]
    have h3 := mul_le_mul_of_nonneg_left (hz j) hm
    refine le_trans (le_of_eq ?_) (add_le_add_right h3 _)
    simp only [Pi.one_apply, Nat.cast_one]
    field_simp; ring

/-- Coding beats routing exactly for `489 / 14 < c < 39`. -/
theorem gain {c : ℝ} (hc : 0 ≤ c) : Gain N S (withCap cap o c) 1 ↔ 489 / 14 < c ∧ c < 39 := by
  have hf := K.flow hc
  constructor
  · rintro ⟨r, hr, hlt⟩
    have h1 := hlt _ hf.1
    have h2 := K.big c r hr
    have h3 := K.one c r hr
    constructor
    · by_contra h
      push Not at h
      rw [min_eq_left (a := (24 + c) / 60) (by rw [div_le_div_iff₀] <;> linarith),
        min_eq_left (by rw [div_le_one] <;> linarith)] at h1
      linarith
    · by_contra h
      push Not at h
      rw [min_eq_right (a := (24 + c) / 60) (by rw [div_le_div_iff₀] <;> linarith),
        min_eq_right (by rw [le_div_iff₀] <;> linarith)] at h1
      linarith
  · rintro ⟨h1, h2⟩
    have h3 := K.dist c
    rcases le_total 38 c with h | h
    · refine ⟨1, K.code_rate_one h, fun r' hr' => lt_of_le_of_lt (h3 r' hr') ?_⟩
      rw [div_lt_one] <;> linarith
    · have h4 : (189 + c) / 228 < 1 - (38 - c) / 172 := by
        rw [div_lt_iff₀ (by norm_num)]; linarith
      obtain ⟨m, h5, h6⟩ := exists_between h4
      exact ⟨m, K.code_between h1.le h h6, fun r' hr' => lt_of_le_of_lt (h3 r' hr') h5⟩

/-- The best routing rate for `c = 38`. -/
theorem flow_38 : IsGreatest {r | RouteRate N S (fun e => cap e) 1 r} (227 / 228) := by
  have := K.flow (c := 38) (by norm_num)
  rw [withCap_38 K.cap38] at this
  norm_num at this
  exact this

/-- The coding capacity for `c = 38`. -/
theorem code_38 : IsLUB {r | CodeRate N S (fun e => cap e) 1 r} 1 := by
  have h1 := K.code_rate_one (c := 38) (le_refl _)
  rw [withCap_38 K.cap38] at h1
  refine ⟨fun r hr => ?_, fun b hb => hb h1⟩
  have hr' : CodeRate N S (withCap cap o 38) 1 r := by rw [withCap_38 K.cap38]; exact hr
  exact K.one 38 r hr'

/-- The same capacity for codes that run in rounds. -/
theorem round_38 : IsLUB {r | RoundRate N S cap 1 r} 1 := by
  refine ⟨fun r hr => K.code_38.1 hr.codeRate, fun b hb => ?_⟩
  have h1 := K.code_rate_one (c := 38) (le_refl _)
  rw [withCap_38 K.cap38] at h1
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨m, h2, h3⟩ := exists_between (max_lt hr zero_lt_one)
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) h2)
    (hb (roundRate_of_codeRate (fun _ => zero_le_one) h1
      ((le_max_right _ _).trans h2.le) h3))

end Curve

end PlanarGap
