import PlanarGap.Curve

/-!
# The rates of the network if the capacity of `OZ` varies
-/

open Finset

namespace PlanarGap

/-- The capacities if the edge `OZ` has capacity `c`. -/
abbrev capOZ (c : ℝ) : Fin 52 → ℝ := withCap cap oz c

theorem capOZ_38 : capOZ 38 = fun e => (cap e : ℝ) := withCap_38 (by decide +kernel)

/-! ### Upper bounds -/

/-- Distances between all vertices. -/
def distN (a b : Fin 29) : ℕ := (Data.distT.getD a []).getD b 0

theorem distN_step : ∀ a e, distN a (net.ends e).1 ≤ distN a (net.ends e).2 + 1 ∧
    distN a (net.ends e).2 ≤ distN a (net.ends e).1 + 1 := by decide +kernel

theorem distN_self : ∀ a, distN a a = 0 := by decide +kernel

/-- Every path has at least the length in the table. -/
theorem distN_le {a b : Fin 29} {p : List (Fin 52 × Fin 29)} (h : net.IsPath a p b) :
    (distN a b : ℝ) ≤ len (fun _ => 1) p := by
  have := potential_le (l := fun _ : Fin 52 => (1 : ℝ)) (fun v => (distN a v : ℝ)) (by
    intro e
    have h1 : (distN a (net.ends e).1 : ℝ) ≤ distN a (net.ends e).2 + 1 := by
      exact_mod_cast (distN_step a e).1
    have h2 : (distN a (net.ends e).2 : ℝ) ≤ distN a (net.ends e).1 + 1 := by
      exact_mod_cast (distN_step a e).2
    rw [abs_le]; constructor <;> linarith) p a b h.1
  simpa [distN_self a] using this

theorem sum_dist : ∑ j, distN (sess.src j) (sess.dst j) = 228 := by decide +kernel

/-- `Z` and all vertices of type `A, B, L, R`. -/
def bigSide (v : Fin 29) : Prop := v.1 ∈ [1, 5, 6, 9, 10, 14, 15, 18, 19, 23, 24, 27, 28]

instance : DecidablePred bigSide := fun v => by unfold bigSide; infer_instance

/-- The cut that separates all sessions. -/
theorem code_big {c r : ℝ} (h : CodeRate net sess (capOZ c) 1 r) : r ≤ (24 + c) / 60 := by
  have := h.cut bigSide
  unfold capOZ at this
  rw [sum_withCap _ _ _ (by decide +kernel)] at this
  have e1 : (∑ j with ¬ (bigSide (sess.src j) ↔ bigSide (sess.dst j)), (1 : Fin 60 → ℝ) j) = 60 := by
    have : (univ.filter fun j => ¬ (bigSide (sess.src j) ↔ bigSide (sess.dst j))).card = 60 := by
      decide +kernel
    simp [this]
  have e2 : (∑ e with net.Crosses bigSide e ∧ e ≠ oz, cap e) = 24 := by decide +kernel
  rw [e1, e2] at this
  rw [le_div_iff₀ (by norm_num)]
  push_cast at this
  linarith

/-- The cut around the vertex `C` of the first fan. -/
theorem code_one {c r : ℝ} (h : CodeRate net sess (capOZ c) 1 r) : r ≤ 1 := by
  have := h.cut (fun v => v = 7)
  have e1 : (∑ j with ¬ (sess.src j = 7 ↔ sess.dst j = 7), (1 : Fin 60 → ℝ) j) = 8 := by
    have : (univ.filter fun j => ¬ (sess.src j = 7 ↔ sess.dst j = 7)).card = 8 := by
      decide +kernel
    simp [this]
  have e2 : (∑ e with net.Crosses (fun v => v = 7) e, capOZ c e) = 8 := by
    have h1 : ∑ e with net.Crosses (fun v => v = 7) e, cap e = 8 := by decide +kernel
    have h2 : ∀ e, net.Crosses (fun v => v = 7) e → e ≠ oz := by decide +kernel
    have : ((∑ e with net.Crosses (fun v => v = 7) e, cap e : ℕ) : ℝ) = 8 := by
      rw [h1]; norm_num
    rw [← this]
    push_cast
    refine Finset.sum_congr rfl fun e he => ?_
    simp [capOZ, withCap, h2 e (by simpa using he)]
  rw [e1, e2] at this
  linarith

/-- The distance bound for routing. -/
theorem route_dist {c r : ℝ} (h : RouteRate net sess (capOZ c) 1 r) : r ≤ (189 + c) / 228 := by
  have := Routable.weighted h (l := fun _ => 1) (fun _ => zero_le_one)
    (d := fun j => (distN (sess.src j) (sess.dst j) : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun j p hp => distN_le hp)
  have e1 : ∑ j, (distN (sess.src j) (sess.dst j) : ℝ) * (r * (1 : Fin 60 → ℝ) j) = 228 * r := by
    have h1 : ((∑ j, distN (sess.src j) (sess.dst j) : ℕ) : ℝ) = 228 := by
      rw [sum_dist]; norm_num
    rw [← h1]; push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp
  have e2 : ∑ e, (1 : ℝ) * capOZ c e = 189 + c := by
    have := sum_withCap cap oz (fun _ => True) trivial c
    have h2 : (∑ e with True ∧ e ≠ oz, cap e) = 189 := by decide +kernel
    rw [h2] at this
    simpa [capOZ] using this
  rw [e1, e2] at this
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-! ### Three routings -/

/-- Sessions of a table with unit demands. -/
def ses60 (n : ℕ) : Fin 60 := Fin.ofNat 60 n

/-- The routing for the critical capacity. -/
def lowTable : Table (Fin 29) (Fin 52) (Fin 60) := readTable ses60 Data.routeLow

/-- The routing for the capacity 39. -/
def topTable : Table (Fin 29) (Fin 52) (Fin 60) := readTable ses60 Data.routeTop

theorem carries_low : Carries net sess (ofTable 112 lowTable) (capOZ (489 / 14))
    (fun j => 55 / 56 * (1 : Fin 60 → ℝ) j) := by
  have := route_of_table (N := net) (S := sess) (cap := cap) (o := oz) (D := 112) (a := 489) (b := 14) (p := 55) (q := 56) (by norm_num)
    (by norm_num) (by norm_num) lowTable (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using this

theorem carries_top : Carries net sess (ofTable 176 topTable) (capOZ 39)
    (fun j => 1 * (1 : Fin 60 → ℝ) j) := by
  have := route_of_table (N := net) (S := sess) (cap := cap) (o := oz) (D := 176) (a := 39) (b := 1) (p := 1) (q := 1) (by norm_num) (by norm_num)
    (by norm_num) topTable (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using this

theorem route_zero : RouteRate net sess (capOZ 0) 1 (2 / 5) := by
  have := (route_of_table (N := net) (S := sess) (cap := cap) (o := oz) (D := 5) (a := 0) (b := 1) (p := 2) (q := 5) (by norm_num) (by norm_num)
    (by norm_num) (readTable ses60 Data.routeZero) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).routable
  show Routable net sess (capOZ 0) fun j => 2 / 5 * (1 : Fin 60 → ℝ) j
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_div] using this

theorem route_low : RouteRate net sess (capOZ (489 / 14)) 1 (55 / 56) := carries_low.routable

theorem route_top : RouteRate net sess (capOZ 39) 1 1 := carries_top.routable

/-- All facts about the network that determine its rates. -/
theorem curve : Curve net sess cap oz where
  big _ _ h := code_big h
  one _ _ h := code_one h
  dist _ _ h := route_dist h
  zero := route_zero
  low := route_low
  top := route_top
  code := scheme_ach
  cap38 := by decide +kernel

/-- **Theorem 2, first part.** The best routing rate for every capacity `c` of `OZ`. -/
theorem flow_capacity {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest {r | RouteRate net sess (capOZ c) 1 r}
      (min (min ((24 + c) / 60) ((189 + c) / 228)) 1) := curve.flow hc

/-- **Theorem 2, second part.** Coding beats routing exactly for `489 / 14 < c < 39`. -/
theorem gain_capacity {c : ℝ} (hc : 0 ≤ c) :
    Gain net sess (capOZ c) 1 ↔ 489 / 14 < c ∧ c < 39 := curve.gain hc

/-- **Theorem 1.** The best routing rate of the network. -/
theorem flow_net : IsGreatest {r | RouteRate net sess (fun e => cap e) 1 r} (227 / 228) :=
  curve.flow_38

/-- **Theorem 1.** The coding capacity of the network. -/
theorem code_net : IsLUB {r | CodeRate net sess (fun e => cap e) 1 r} 1 := curve.code_38

/-- **Theorem 1.** The same capacity for codes that run in rounds. -/
theorem round_net : IsLUB {r | RoundRate net sess cap 1 r} 1 := curve.round_38

/-- `n` symbols in `n + 3` rounds beat every routing exactly for `n ≥ 682`. -/
theorem rate_682 (n : ℕ) : (227 / 228 : ℝ) < n / (n + 3) ↔ 682 ≤ n := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  constructor
  · intro h
    have : 227 * (n + 3) < n * 228 := by exact_mod_cast h
    omega
  · intro h
    have : (682 : ℝ) ≤ n := by exact_mod_cast h
    linarith

end PlanarGap
