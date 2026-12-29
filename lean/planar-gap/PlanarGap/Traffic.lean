import PlanarGap.Capacity

/-!
# Two fans exchange a fraction of their local traffic

The sessions are the 60 sessions of the network and 12 new ones. The new ones replace a fraction
`θ` of the local sessions of fans 1 and 2 and lead to the corresponding vertex of the other fan.
-/

open Finset

namespace PlanarGap

/-! ### Additional sessions without traffic -/

/-- A code also serves a larger list of sessions, without traffic for the new ones. -/
def Code.more {V E J J' : Type} {N : Net V E} {S : Sess V J} {S' : Sess V J'} {A : Type}
    {v : J → ℕ} (P : Code N S A v) :
    Code N ⟨Sum.elim S.src S'.src, Sum.elim S.dst S'.dst⟩ A (Sum.elim v fun _ : J' => 0) where
  ι := P.ι
  fin := P.fin
  edge := P.edge
  tx := P.tx
  rx := P.rx
  joins := P.joins
  time := P.time
  val := fun i x => P.val i fun m => x ⟨.inl m.1, m.2⟩
  causal := fun i x y hx hk => P.causal i _ _ (fun m hm => hx ⟨.inl m.1, m.2⟩ hm) hk
  decode := by
    rintro ⟨j | j, l⟩ x y hx hk
    · exact P.decode ⟨j, l⟩ (fun m => x ⟨.inl m.1, m.2⟩) (fun m => y ⟨.inl m.1, m.2⟩)
        (fun m hm => hx ⟨.inl m.1, m.2⟩ hm) hk
    · exact l.elim0

theorem Code.more_linear {V E J J' : Type} {N : Net V E} {S : Sess V J} {S' : Sess V J'} {F : Type}
    [Field F] {v : J → ℕ} {P : Code N S F v} (hP : P.IsLinear) :
    (P.more (S' := S')).IsLinear := by
  intro i
  obtain ⟨L, hL⟩ := hP i
  exact ⟨L.comp (LinearMap.funLeft F F fun m => ⟨.inl m.1, m.2⟩), fun x => hL _⟩

/-! ### The exchange -/

/-- The new sessions. -/
def newSess : Sess (Fin 29) (Fin 12) where
  src j := (pick 29 Data.exchT j).1
  dst j := (pick 29 Data.exchT j).2

/-- The 60 old and the 12 new sessions. -/
def exchange : Sess (Fin 29) (Fin 60 ⊕ Fin 12) :=
  ⟨Sum.elim sess.src newSess.src, Sum.elim sess.dst newSess.dst⟩

/-- The first twelve sessions are the local sessions of fans 1 and 2. Of each, the fraction `θ` goes
to the new session with the same number. -/
def demand (θ : ℝ) : Fin 60 ⊕ Fin 12 → ℝ :=
  Sum.elim (fun j => if j.1 < 12 then 1 - θ else 1) fun _ => θ

/-- The same number in the other one of fans 1 and 2. Fan 1 has the vertices 2 to 10. -/
def other (v : Fin 29) : Fin 29 :=
  if 2 ≤ v.1 ∧ v.1 < 11 then Fin.ofNat 29 (v + 9)
  else if 11 ≤ v.1 ∧ v.1 < 20 then Fin.ofNat 29 (v - 9) else v

/-- Session `j` of the first twelve starts and ends in the same fan, and the new session `j` has the
same source and the corresponding destination in the other fan. All 72 pairs are different. -/
theorem exchange_basic :
    (∀ j : Fin 12, newSess.src j = sess.src (Fin.ofNat 60 j) ∧
      newSess.dst j = other (sess.dst (Fin.ofNat 60 j)) ∧
      ((2 ≤ (sess.src (Fin.ofNat 60 j)).1 ∧ (sess.src (Fin.ofNat 60 j)).1 < 11 ∧
        2 ≤ (sess.dst (Fin.ofNat 60 j)).1 ∧ (sess.dst (Fin.ofNat 60 j)).1 < 11) ∨
       (11 ≤ (sess.src (Fin.ofNat 60 j)).1 ∧ (sess.src (Fin.ofNat 60 j)).1 < 20 ∧
        11 ≤ (sess.dst (Fin.ofNat 60 j)).1 ∧ (sess.dst (Fin.ofNat 60 j)).1 < 20))) ∧
    (∀ e, (net.ends e).1 = 0 ∨ (net.ends e).2 = 0 ∨ (net.ends e).1 = 1 ∨ (net.ends e).2 = 1 ∨
      ∃ f, cap f = cap e ∧ net.ends f = (other (net.ends e).1, other (net.ends e).2)) ∧
    Function.Injective fun j => (exchange.src j, exchange.dst j) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : ∀ i j, (exchange.src i, exchange.dst i) = (exchange.src j, exchange.dst j) → i = j := by
    decide +kernel
  exact this

theorem demand_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ∀ j, 0 ≤ demand θ j := by
  rintro (j | j)
  · show 0 ≤ if j.1 < 12 then 1 - θ else 1
    split_ifs <;> linarith
  · exact h0

/-- Demands are affine in `θ`. -/
theorem sum_demand (θ : ℝ) (s : Finset (Fin 60 ⊕ Fin 12)) (d : Fin 60 ⊕ Fin 12 → ℕ) :
    ∑ j ∈ s, (d j : ℝ) * demand θ j =
      ((∑ j ∈ s, d j * (if j.isLeft then 1 else 0) : ℕ) : ℝ) +
        θ * ((∑ j ∈ s, (d j : ℤ) *
          (Sum.elim (fun j : Fin 60 => if j.1 < 12 then -1 else 0) (fun _ => 1) j) : ℤ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with j | j
  · simp only [demand, Sum.elim_inl, Sum.isLeft_inl, ite_true]
    split_ifs <;> push_cast <;> ring
  · simp [demand]; ring

/-! ### Upper bounds -/

/-- The nine vertices of fan 1. -/
def fan (v : Fin 29) : Prop := 2 ≤ v.1 ∧ v.1 < 11

instance : DecidablePred fan := fun v => by unfold fan; infer_instance

theorem code_fan {θ r : ℝ} (h0 : 0 ≤ θ)
    (h : CodeRate net exchange (fun e => cap e) (demand θ) r) : r ≤ 39 / (28 + 12 * θ) := by
  have := h.cut fan
  have e1 : ∑ j with ¬ (fan (exchange.src j) ↔ fan (exchange.dst j)), demand θ j =
      28 + 12 * θ := by
    have h1 := sum_demand θ
      (univ.filter fun j => ¬ (fan (exchange.src j) ↔ fan (exchange.dst j))) (fun _ => 1)
    have h2 : (∑ j ∈ univ.filter (fun j => ¬ (fan (exchange.src j) ↔ fan (exchange.dst j))),
        1 * (if j.isLeft then 1 else 0)) = 28 := by decide +kernel
    have h3 : (∑ j ∈ univ.filter (fun j => ¬ (fan (exchange.src j) ↔ fan (exchange.dst j))),
        ((1 : ℕ) : ℤ) *
          (Sum.elim (fun j : Fin 60 => if j.1 < 12 then -1 else 0) (fun _ => 1) j)) = 12 := by
      decide +kernel
    rw [h2, h3] at h1
    simp only [Nat.cast_one, one_mul] at h1
    rw [h1]; push_cast; ring
  have e2 : ((∑ e with net.Crosses fan e, cap e : ℕ) : ℝ) = 39 := by
    have : ∑ e with net.Crosses fan e, cap e = 39 := by decide +kernel
    rw [this]; norm_num
  rw [e1] at this
  push_cast at e2
  rw [e2] at this
  rw [le_div_iff₀ (by linarith)]
  exact this

theorem route_dist' {θ r : ℝ}
    (h : RouteRate net exchange (fun e => cap e) (demand θ) r) : r ≤ 227 / 228 := by
  have := Routable.weighted h (l := fun _ => 1) (fun _ => zero_le_one)
    (d := fun j => (distN (exchange.src j) (exchange.dst j) : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun j p hp => distN_le hp)
  have e1 : ∑ j, (distN (exchange.src j) (exchange.dst j) : ℝ) * (r * demand θ j) = 228 * r := by
    have h1 := sum_demand θ univ fun j => distN (exchange.src j) (exchange.dst j)
    have h2 : (∑ j, distN (exchange.src j) (exchange.dst j) *
        (if j.isLeft then 1 else 0)) = 228 := by decide +kernel
    have h3 : (∑ j, (distN (exchange.src j) (exchange.dst j) : ℤ) *
          (Sum.elim (fun j : Fin 60 => if j.1 < 12 then -1 else 0) (fun _ => 1) j)) = 0 := by
      decide +kernel
    rw [h2, h3] at h1
    calc _ = r * ∑ j, (distN (exchange.src j) (exchange.dst j) : ℝ) * demand θ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 228 * r := by rw [h1]; push_cast; ring
  have e2 : ∑ e, (1 : ℝ) * (cap e : ℝ) = 227 := by
    have : ((∑ e, cap e : ℕ) : ℝ) = 227 := by rw [net_basic.2.2.2.1]; norm_num
    push_cast at this
    simpa using this
  rw [e1, e2] at this
  linarith

/-! ### Routings -/

/-- Sessions of a table with 72 sessions. -/
def ses72 (n : ℕ) : Fin 60 ⊕ Fin 12 :=
  if n < 60 then .inl (Fin.ofNat 60 n) else .inr (Fin.ofNat 12 (n - 60))

/-- Check a table for the demands `1 - a / b` and `a / b`, and the rate `p / q`. -/
theorem route_of_table' {D a b p q : ℕ} (hD : 0 < D) (hb : 0 < b) (hq : 0 < q) (hab : a ≤ b)
    (l : Table (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12))
    (h1 : ∀ y ∈ l, net.IsPath (exchange.src y.1) y.2.1 (exchange.dst y.1))
    (h2 : ∀ e, usedN l e ≤ D * cap e)
    (h3 : ∀ j, D * p * (Sum.elim (fun j : Fin 60 => if j.1 < 12 then b - a else b) (fun _ => a) j) ≤
      servedN l j * q * b) :
    Carries net exchange (ofTable D l) (fun e => cap e) (fun j => p / q * demand (a / b) j) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine carries_ofTable hD h1 (fun e => by exact_mod_cast h2 e) (fun j => ?_)
  have h : (D : ℝ) * p * ((Sum.elim (fun j : Fin 60 => if j.1 < 12 then b - a else b)
      (fun _ => a) j : ℕ) : ℝ) ≤ servedN l j * q * b := by exact_mod_cast h3 j
  have e : demand (a / b) j * b = ((Sum.elim (fun j : Fin 60 => if j.1 < 12 then b - a else b)
      (fun _ => a) j : ℕ) : ℝ) := by
    rcases j with j | j
    · simp only [demand, Sum.elim_inl]
      split_ifs
      · rw [Nat.cast_sub hab]; field_simp
      · ring
    · simp only [demand, Sum.elim_inr]; field_simp
  rw [← e] at h
  refine le_of_mul_le_mul_right
    (le_trans (le_of_eq ?_) (h.trans (le_of_eq (mul_assoc _ _ _)))) (mul_pos hq' hb')
  field_simp

/-- The routing at the critical fraction. -/
def starTable : Table (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12) := readTable ses72 Data.routeStar

theorem carries_star : Carries net exchange (ofTable 1368 starTable) (fun e => cap e)
    (fun j => 227 / 228 * demand (634 / 681) j) := by
  have := route_of_table' (D := 1368) (a := 634) (b := 681) (p := 227) (q := 228) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) starTable (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_ofNat] using this

theorem route_star : RouteRate net exchange (fun e => cap e) (demand (634 / 681)) (227 / 228) :=
  carries_star.routable

theorem route_full : RouteRate net exchange (fun e => cap e) (demand 1) (39 / 40) := by
  have := (route_of_table' (D := 80) (a := 1) (b := 1) (p := 39) (q := 40) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (readTable ses72 Data.routeFull) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).routable
  show Routable net exchange (fun e => (cap e : ℝ)) fun j => 39 / 40 * demand 1 j
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using this

/-- A routing of the original network, for the larger list of sessions. -/
def lift (R : List (Part (Fin 29) (Fin 52) (Fin 60))) :
    List (Part (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12)) :=
  R.map fun x => ⟨.inl x.sess, x.path, x.amount⟩

theorem carries_lift {R : List (Part (Fin 29) (Fin 52) (Fin 60))} {C : Fin 52 → ℝ} {r : ℝ}
    (h : Carries net sess R C (fun j => r * (1 : Fin 60 → ℝ) j)) :
    Carries net exchange (lift R) C (fun j => r * demand 0 j) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ j, served (lift R) (.inl j) = served R j := by
    intro j
    unfold served lift
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => by simp [Sum.inl.injEq]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h1 x hx
  · rintro (j | j)
    · rw [hs]
      refine le_trans (le_of_eq ?_) (h2 j)
      simp [demand]
    · refine le_trans (le_of_eq (by simp [demand])) (List.sum_nonneg ?_)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      simp
  · intro e
    have : used (lift R) e = used R e := by
      unfold used lift
      rw [List.map_map]
      congr 1
    rw [this]; exact h3 e

/-- The routing of the original network. -/
theorem route_start : RouteRate net exchange (fun e => cap e) (demand 0) (227 / 228) := by
  obtain ⟨R, h⟩ := flow_net.1
  exact (carries_lift (R := R) h).routable

/-- Time sharing: the reciprocals of the rates are affine in `θ`. -/
theorem route_share {a b θ r s t : ℝ} {C : Fin 52 → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (ha : RouteRate net exchange C (demand a) r)
    (hb : RouteRate net exchange C (demand b) s) (h1 : t = α * r + β * s)
    (h2 : t * θ = α * r * a + β * s * b) : RouteRate net exchange C (demand θ) t := by
  refine Routable.comb ha hb hα hβ (fun e => le_of_eq (by rw [← add_mul, hαβ, one_mul]))
    (fun j => le_of_eq ?_)
  rcases j with j | j
  · simp only [demand, Sum.elim_inl]
    split_ifs
    · linear_combination h1 - h2
    · linear_combination h1
  · simp only [demand, Sum.elim_inr]
    linear_combination h2

/-- **Theorem 3, first part.** The best routing rate if the fraction `θ` is exchanged. -/
theorem flow_traffic {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsGreatest {r | RouteRate net exchange (fun e => cap e) (demand θ) r}
      (min (227 / 228) (39 / (28 + 12 * θ))) := by
  have hpos : 0 < 28 + 12 * θ := by linarith
  constructor
  · show RouteRate net exchange _ (demand θ) _
    rcases le_total θ (634 / 681) with h | h
    · rw [min_eq_left (by rw [div_le_div_iff₀ (by norm_num) hpos]; linarith)]
      refine route_share (α := 1 - θ * 681 / 634) (β := θ * 681 / 634) (by linarith)
        (by positivity) (by ring) route_start route_star (by ring) (by ring)
    · rw [min_eq_right (by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith)]
      -- weights `t (1 - μ) / r` and `t μ / s` with `θ = (1 - μ) θ* + μ`
      refine route_share (a := 634 / 681) (b := 1) (r := 227 / 228) (s := 39 / 40)
        (α := 39 / (28 + 12 * θ) * ((1 - θ) * 681 / 47) * (228 / 227))
        (β := 39 / (28 + 12 * θ) * (1 - (1 - θ) * 681 / 47) * (40 / 39))
        ?_ ?_ ?_ route_star route_full ?_ ?_
      · have : 0 ≤ 1 - θ := by linarith
        positivity
      · have : 0 ≤ 1 - (1 - θ) * 681 / 47 := by linarith
        positivity
      all_goals field_simp; ring
  · intro r hr
    exact le_min (route_dist' hr)
      (RouteRate.le_of_code (demand_nonneg h0 h1) hr fun _ h => code_fan h0 h)

/-! ### Coding -/

theorem scheme_exchange : Ach net exchange 2 cap (Sum.elim (fun _ => 1) fun _ => 0) := by
  obtain ⟨P, hP⟩ := scheme_ach
  exact ⟨P.more (S' := newSess), hP⟩

theorem scheme_exchange_lin (F : Type) [Field F] :
    LinAch net exchange F cap (Sum.elim (fun _ => 1) fun _ => 0) := by
  obtain ⟨P, hl, hP⟩ := scheme_lin F
  exact ⟨P.more (S' := newSess), Code.more_linear hl, hP⟩

/-- The shares of the code and of the routing at the critical fraction. -/
theorem shares {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 634 / 681) :
    0 ≤ (634 - 681 * θ) / (634 + 3 * θ) ∧
    ∃ R, Valid net exchange R ∧
      (∀ e, (634 - 681 * θ) / (634 + 3 * θ) * (cap e : ℝ) + used R e ≤ cap e) ∧
      ∀ j, 634 / (634 + 3 * θ) * demand θ j ≤ (634 - 681 * θ) / (634 + 3 * θ) *
        ((Sum.elim (fun _ => 1) (fun _ => 0) j : ℕ) : ℝ) + served R j := by
  obtain ⟨R, hR, hz, hC⟩ := route_star
  have hpos : 0 < 634 + 3 * θ := by linarith
  have hl : 0 ≤ (634 - 681 * θ) / (634 + 3 * θ) := div_nonneg (by linarith) hpos.le
  have hm : 0 ≤ 684 * θ / (634 + 3 * θ) := by positivity
  refine ⟨hl, times (684 * θ / (634 + 3 * θ)) R, Valid.times hm hR, fun e => ?_, fun j => ?_⟩
  · rw [used_times]
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (hC e) hm) _) (le_of_eq ?_)
    field_simp; ring
  · rw [served_times]
    refine le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_of_nonneg_left (hz j) hm) _)
    rcases j with j | j
    · simp only [demand, Sum.elim_inl, Nat.cast_one]
      split_ifs <;> field_simp <;> ring
    · simp only [demand, Sum.elim_inr, Nat.cast_zero]
      field_simp; ring

/-- The code together with paths achieves every rate below `634 / (634 + 3 θ)`. -/
theorem code_traffic {θ r : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 634 / 681)
    (hr : r < 634 / (634 + 3 * θ)) : CodeRate net exchange (fun e => cap e) (demand θ) r := by
  obtain ⟨hl, R, hR, hC, hz⟩ := shares h0 h1
  exact mix (q := 2) (le_refl _) scheme_exchange hl hR (demand_nonneg h0 (by linarith)) hC hz hr

/-- The same holds for linear codes over every field that run in rounds. -/
theorem linear_traffic (F : Type) [Field F] {θ r : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 634 / 681)
    (hr0 : 0 ≤ r) (hr : r < 634 / (634 + 3 * θ)) : LinRate net exchange F cap (demand θ) r := by
  obtain ⟨hl, R, hR, hC, hz⟩ := shares h0 h1
  exact (scheme_exchange_lin F).mix hl hR (demand_nonneg h0 (by linarith)) hC hz hr0 hr

/-- **Theorem 3, second part.** Coding beats routing exactly for `θ < 634 / 681`. -/
theorem gain_traffic {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Gain net exchange (fun e => cap e) (demand θ) ↔ θ < 634 / 681 := by
  have hpos : 0 < 28 + 12 * θ := by linarith
  have hf := flow_traffic h0 h1
  constructor
  · rintro ⟨r, hr, hlt⟩
    by_contra h
    push Not at h
    have h2 := hlt _ hf.1
    rw [min_eq_right (by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith)] at h2
    linarith [code_fan h0 hr]
  · intro h
    have h4 : (227 / 228 : ℝ) < 634 / (634 + 3 * θ) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    obtain ⟨m, h5, h6⟩ := exists_between h4
    exact ⟨m, code_traffic h0 h.le h6, fun r' hr' => lt_of_le_of_lt (route_dist' hr') h5⟩

end PlanarGap
