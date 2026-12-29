import PlanarGap.FanRoute

/-!
# The best routing rate of the network with `m` fans

We add up the bypasses and the traffic through the hub. All edges are used exactly to capacity.
-/

open Finset

namespace PlanarGap

variable {m : ℕ}

theorem card_two_fst (j : Fin m) : #{e : Two m | e.1.1 = j} = m - 1 := by
  rw [← card_two_snd j]
  refine Finset.card_bij (fun e _ => ⟨(e.1.2, e.1.1), e.2.symm⟩) ?_ ?_ ?_
  · intro e he; simpa using he
  · rintro ⟨⟨a, b⟩, h⟩ _ ⟨⟨a', b'⟩, h'⟩ _ h2
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.2, h2.1⟩
  · rintro ⟨⟨a, b⟩, h⟩ he
    exact ⟨⟨(b, a), h.symm⟩, by simpa using he, rfl⟩

/-- Every fan is the first and the second fan of `m - 1` pairs. -/
theorem sum_two_fst (f : Fin m → ℝ) : ∑ e : Two m, f e.1.1 = (m - 1 : ℕ) * ∑ i, f i := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun e : Two m => e.1.1) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2], Finset.sum_const,
    card_two_fst, nsmul_eq_mul]

theorem sum_two_snd (f : Fin m → ℝ) : ∑ e : Two m, f e.1.2 = (m - 1 : ℕ) * ∑ i, f i := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun e : Two m => e.1.2) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2], Finset.sum_const,
    card_two_snd, nsmul_eq_mul]

theorem ite_two_fst (i : Fin m) (c : ℝ) :
    (∑ e : Two m, if e.1.1 = i then c else 0) = c * ((m - 1 : ℕ) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, card_two_fst, nsmul_eq_mul, mul_comm]

theorem ite_two_snd (i : Fin m) (c : ℝ) :
    (∑ e : Two m, if e.1.2 = i then c else 0) = c * ((m - 1 : ℕ) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, card_two_snd, nsmul_eq_mul, mul_comm]

variable [NeZero m]

/-- The traffic of a session that goes through the hub. -/
def rest (v0 vx r : ℝ) : Ses m → ℝ
  | .list _ 0 _ => v0
  | .list _ _ _ => r
  | .x _ _ => vx
  | _ => r

/-- Count the traffic through the hub at its ends. -/
theorem hub_total (T : Vtx m → ℝ) (v0 vx r : ℝ) :
    ∑ j, rest v0 vx r j * (T ((fanSess m).src j) + T ((fanSess m).dst j)) =
      ∑ s, ∑ i, ((((m - 1 : ℕ) : ℝ) * (v0 + r) + vx + r) * T (.fan i (.A s)) +
        (((m - 1 : ℕ) : ℝ) * (v0 + 2 * r) + 2 * r) * T (.fan i (.C s)) +
        (((m - 1 : ℕ) : ℝ) * r + 2 * r) * T (.fan i (.L s)) + vx * T (.fan i (.N s)) +
        r * T (.fan i .V)) := by
  have shift : ∀ f : Fin m → ℝ, ∑ i, f (i + 1) = ∑ i, f i :=
    fun f => Equiv.sum_comp (Equiv.addRight (1 : Fin m)) f
  rw [sum_ses]
  have e1 : ∀ s, ∑ k, ∑ e : Two m, rest v0 vx r (.list s k e) *
      (T ((fanSess m).src (.list s k e)) + T ((fanSess m).dst (.list s k e))) =
      ((m - 1 : ℕ) : ℝ) * (v0 * (∑ i, T (.fan i (.A s)) + ∑ i, T (.fan i (.C s))) +
        r * (∑ i, T (.fan i (.A !s)) + ∑ i, T (.fan i (.C s))) +
        r * (∑ i, T (.fan i (.L s)) + ∑ i, T (.fan i (.C s)))) := by
    intro s
    simp only [Fin.sum_univ_three, rest, fanSess, sender, mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_two_fst fun i => T (.fan i (.A s)), sum_two_fst fun i => T (.fan i (.A !s)),
      sum_two_fst fun i => T (.fan i (.L s)), sum_two_snd fun i => T (.fan i (.C s))]
    ring
  simp only [e1]
  simp only [Fintype.sum_bool, rest, fanSess, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    shift fun i => T (.fan i (.A true)), shift fun i => T (.fan i (.A false)), Bool.not_true,
    Bool.not_false]
  ring

/-- The proportions at the far vertices. -/
def split (a0 a1 a2 c1 c2 l0 l1 : ℝ) : Kind → Fin 3 → ℝ
  | .A _, 0 => a0
  | .A _, 1 => a1
  | .A _, 2 => a2
  | .C _, 1 => c1
  | .C _, 2 => c2
  | .L _, 0 => l0
  | .L _, 1 => l1
  | _, _ => 0

set_option maxHeartbeats 4000000 in
/-- Conditions under which bypasses of weights `a, b, c` for the sessions from `B` to `U` and `z, l`
for the sessions from `A'` to `C` can be completed through the hub to a routing of rate `r`. The
sessions from `A'` to `C` share `z` and `l` equally. -/
theorem complete (hm : 2 ≤ m) {a b c z l r a0 a1 a2 c1 c2 l0 l1 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hl : 0 ≤ l) (hx : a + b + c ≤ r) (hr : z + l ≤ (m - 1 : ℕ) * r)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ c1) (h4 : 0 ≤ c2) (h5 : 0 ≤ l0) (h6 : 0 ≤ l1)
    (sa : a0 + a1 + a2 = 1) (sc : c1 + c2 = 1) (sl : l0 + l1 = 1)
    {VA VC VL : ℝ} (hVA : VA = 2 * m * r - (z + l) - (a + b + c)) (hVC : VC = (3 * m - 1) * r - (z + l))
    (hVL : VL = (m + 1) * r)
    (cAZ : VA * a0 + (2 * b + 2 * z + l) ≤ 2 * m - 1) (cAN : VA * a1 + (a + b) ≤ 1)
    (cAV : VA * a2 + (2 * a + c + z) ≤ 1) (cCN : VC * c1 + (c + l) ≤ 1)
    (cCV : VC * c2 + (c + z) ≤ 3 * m - 2) (cLZ : VL * l0 + l ≤ m - 1) (cLN : VL * l1 + l ≤ 2)
    (cNO : VA * a1 + VC * c1 + VL * l1 + (r - a - b - c) ≤ 4)
    (cVO : 2 * (VA * a2 + VC * c2) + 2 * r ≤ 6 * m - 1)
    (cOZ : 2 * m * (VA * a0 + VL * l0) ≤ 6 * m * (m - 1) + 2) :
    RouteRate (fans m) (fanSess m) (fun e => fanCap m e) 1 r := by
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < (m : ℝ) - 1 := by linarith
  rw [hm1] at hr
  have hr0 : 0 ≤ r := by linarith
  set w := split a0 a1 a2 c1 c2 l0 l1 with hwdef
  have hw : Split w := by
    refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · intro k t
      cases k <;> fin_cases t <;> simp [w, split, *]
    · simp [w, split, Fin.sum_univ_three, sa]
    · simp [w, split, Fin.sum_univ_three, sc]
    · simp [w, split, Fin.sum_univ_three, sl]
  set v0 := r - (z + l) / (m - 1) with hv0
  have hv0' : 0 ≤ v0 := by
    rw [hv0, sub_nonneg, div_le_iff₀ hn]; linarith
  have hrest : ∀ j : Ses m, 0 ≤ rest v0 (r - a - b - c) r j := by
    rintro (⟨s, k, e⟩ | _ | _ | _ | _)
    · fin_cases k <;> simp [rest, hv0', hr0]
    all_goals simp only [rest]; linarith
  have H1 := Routable.sum (N := fans m) (S := fanSess m) (univ : Finset (Ses m))
    fun j _ => (hub_unit hm hw j).smul (hrest j)
  have H2 := Routable.sum (N := fans m) (S := fanSess m) (univ : Finset (Bool × Fin m))
    fun q _ => (((bypass_x q.1 q.2).1.smul ha).add ((bypass_x q.1 q.2).2.1.smul hb)).add
      ((bypass_x q.1 q.2).2.2.smul hc)
  have H3 := Routable.sum (N := fans m) (S := fanSess m) (univ : Finset (Bool × Two m))
    fun q _ => ((bypass_list q.1 q.2).1.smul (div_nonneg hz hn.le)).add
      ((bypass_list q.1 q.2).2.smul (div_nonneg hl hn.le))
  refine Routable.mono ((H1.add H2).add H3) (fun e => ?_) (fun j => ?_)
  · -- loads
    rw [hub_total (fun v => toHub w v e) v0 (r - a - b - c) r, hm1]
    have eA : ((m : ℝ) - 1) * (v0 + r) + (r - a - b - c) + r = VA := by
      rw [hVA, hv0]; field_simp; ring
    have eC : ((m : ℝ) - 1) * (v0 + 2 * r) + 2 * r = VC := by
      rw [hVC, hv0]; field_simp; ring
    have eL : ((m : ℝ) - 1) * r + 2 * r = VL := by rw [hVL]; ring
    rw [eA, eC, eL, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have z1 : z / ((m : ℝ) - 1) * (m - 1) = z := by field_simp
    have l1' : l / ((m : ℝ) - 1) * (m - 1) = l := by field_simp
    have n6 : ((6 * m - 1 : ℕ) : ℝ) = 6 * m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have n2 : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have n3 : ((3 * m - 2 : ℕ) : ℝ) = 3 * m - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rcases e with _ | i | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ <;>
      (try cases s) <;>
      simp [toHub, arm, occ, w, split, Fin.sum_univ_three, Finset.sum_add_distrib, ← Finset.mul_sum,
        fanCap, card_two_fst, card_two_snd, ite_two_fst, ite_two_snd, Finset.filter_eq', hm1, n6, n2,
        n3] <;>
      linarith
  · -- traffic
    simp only [Pi.one_apply, mul_one]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hs : r = v0 + (z / (m - 1) + l / (m - 1)) := by rw [hv0]; ring
    rcases j with ⟨s, k, e⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩
    · fin_cases k <;> cases s <;> simp [rest, Finset.sum_add_distrib] <;> linarith
    · cases s <;> simp [rest, Finset.sum_add_distrib]
    · simp [rest]
    · simp [rest]
    · simp [rest]

/-- The routing of the paper for `m` fans, with `ε = (m - 2) / (4 m (6 m + 1))`. -/
theorem fan_route (hm : 2 ≤ m) : RouteRate (fans m) (fanSess m) (fun e => fanCap m e) 1
    (1 - (m - 2) / (4 * m * (6 * m + 1))) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 4 * m * (6 * m + 1) := by positivity
  set ε : ℝ := (m - 2) / (4 * m * (6 * m + 1)) with hε
  have e1 : 4 * m * (6 * m + 1) * ε = m - 2 := by rw [hε]; field_simp
  have e0 : 0 ≤ ε := div_nonneg (by linarith) hpos.le
  have e2 : (24 * m + 4) * ε < 1 := by
    have h : m * ((24 * m + 4) * ε) < m * 1 := by linarith
    exact lt_of_mul_lt_mul_left h (by linarith)
  have e3 : 2 * ε ≤ m * ε := mul_le_mul_of_nonneg_right hmR e0
  have e4 : 0 ≤ (m : ℝ) * ε := by positivity
  have k : 24 * (m * ε) + 4 * ε < 1 := by linarith
  -- volumes at the far vertices
  have pA : 0 < 2 * m * (1 - ε) - ((6 * m + 1) / 2 * ε + (m + 1) / 2 * ε) -
      ((1 / 4 - (9 * m + 1) / 2 * ε) + (1 / 4 + 5 * m / 2 * ε) + (3 * m - 1) / 2 * ε) := by linarith
  have pC : 0 < (3 * m - 1) * (1 - ε) - ((6 * m + 1) / 2 * ε + (m + 1) / 2 * ε) := by linarith
  have pL : 0 < (m + 1) * (1 - ε) := by linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine complete hm (a := 1 / 4 - (9 * m + 1) / 2 * ε) (b := 1 / 4 + 5 * m / 2 * ε)
    (c := (3 * m - 1) / 2 * ε) (z := (6 * m + 1) / 2 * ε) (l := (m + 1) / 2 * ε)
    (a0 := (2 * m - 1 - (2 * (1 / 4 + 5 * m / 2 * ε) + 2 * ((6 * m + 1) / 2 * ε) + (m + 1) / 2 * ε)) / _)
    (a1 := (1 - ((1 / 4 - (9 * m + 1) / 2 * ε) + (1 / 4 + 5 * m / 2 * ε))) / _)
    (a2 := (1 - (2 * (1 / 4 - (9 * m + 1) / 2 * ε) + (3 * m - 1) / 2 * ε + (6 * m + 1) / 2 * ε)) / _)
    (c1 := (1 - ((3 * m - 1) / 2 * ε + (m + 1) / 2 * ε)) / _)
    (c2 := (3 * m - 2 - ((3 * m - 1) / 2 * ε + (6 * m + 1) / 2 * ε)) / _)
    (l0 := (m - 1 - (m + 1) / 2 * ε) / _) (l1 := (2 - (m + 1) / 2 * ε) / _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (div_nonneg ?_ pA.le) (div_nonneg ?_ pA.le) (div_nonneg ?_ pA.le)
    (div_nonneg ?_ pC.le) (div_nonneg ?_ pC.le) (div_nonneg ?_ pL.le) (div_nonneg ?_ pL.le)
    ?_ ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp only [mul_div_cancel₀ _ pA.ne', mul_div_cancel₀ _ pC.ne', mul_div_cancel₀ _ pL.ne']
  all_goals try rw [hm1]
  all_goals try linarith
  · rw [← add_div, ← add_div, div_eq_one_iff_eq pA.ne']; ring
  · rw [← add_div, div_eq_one_iff_eq pC.ne']; ring
  · rw [← add_div, div_eq_one_iff_eq pL.ne']; ring

/-- The best routing rate of the network with `m` fans. -/
theorem fan_flow (hm : 2 ≤ m) :
    IsGreatest {r | RouteRate (fans m) (fanSess m) (fun e => fanCap m e) 1 r}
      (1 - (m - 2) / (4 * m * (6 * m + 1))) :=
  ⟨fan_route hm, fun _ hr => fan_route_le hm hr⟩

end PlanarGap
