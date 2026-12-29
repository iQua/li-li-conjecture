import PlanarGap.Fans

/-!
# Upper bounds for the network with `m` fans

The sum of the distances bounds routing, and the cut around one vertex `C` bounds coding.
-/

open Finset

namespace PlanarGap

variable {m : ℕ}

/-! ### Distances

`toC j s`, `toN j s` and `toV j` give lower bounds for the distances to the vertices `C s`, `N s` and
`V` of fan `j`. They change by at most one along every edge. -/

/-- Bounds for the distances to `C s` in fan `j`. -/
def toC (j : Fin m) (s : Bool) : Vtx m → ℤ
  | .O => 2
  | .Z => 3
  | .fan i .V => if i = j then 1 else 3
  | .fan i (.N t) => if i = j ∧ t = s then 1 else 3
  | .fan i (.A _) => if i = j then 2 else 4
  | .fan i (.C t) => if i = j then (if t = s then 0 else 2) else 4
  | .fan i (.L t) => if i = j ∧ t = s then 2 else 4

/-- Bounds for the distances to `N s` in fan `j`. -/
def toN (j : Fin m) (s : Bool) : Vtx m → ℤ
  | .O => 1
  | .Z => 2
  | .fan _ .V => 2
  | .fan i (.N t) => if i = j ∧ t = s then 0 else 2
  | .fan i (.A t) => if i = j ∧ t = s then 1 else 3
  | .fan i (.C t) => if i = j ∧ t = s then 1 else 3
  | .fan i (.L t) => if i = j ∧ t = s then 1 else 3

/-- Bounds for the distances to `V` in fan `j`. -/
def toV (j : Fin m) : Vtx m → ℤ
  | .O => 1
  | .Z => 2
  | .fan i .V => if i = j then 0 else 2
  | .fan _ (.N _) => 2
  | .fan i (.A _) => if i = j then 1 else 3
  | .fan i (.C _) => if i = j then 1 else 3
  | .fan _ (.L _) => 3

theorem toC_step (j : Fin m) (s : Bool) (e : Edg m) :
    |toC j s ((fans m).ends e).1 - toC j s ((fans m).ends e).2| ≤ 1 := by
  rcases e with _ | i | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ <;>
    simp only [fans, toC] <;> (try split_ifs) <;> simp_all

theorem toN_step (j : Fin m) (s : Bool) (e : Edg m) :
    |toN j s ((fans m).ends e).1 - toN j s ((fans m).ends e).2| ≤ 1 := by
  rcases e with _ | i | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ <;>
    simp only [fans, toN] <;> (try split_ifs) <;> simp_all

theorem toV_step (j : Fin m) (e : Edg m) :
    |toV j ((fans m).ends e).1 - toV j ((fans m).ends e).2| ≤ 1 := by
  rcases e with _ | i | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ <;>
    simp only [fans, toV] <;> (try split_ifs) <;> simp_all

/-- The distance between the ends of a session. -/
def dSes : Ses m → ℕ
  | .x _ _ => 3
  | .vL _ _ => 3
  | _ => 4

theorem len_of_potential {φ : Vtx m → ℤ}
    (h : ∀ e, |φ ((fans m).ends e).1 - φ ((fans m).ends e).2| ≤ 1) {a b : Vtx m}
    {p : List (Edg m × Vtx m)} (hp : (fans m).IsWalk a p b) :
    (|φ a - φ b| : ℤ) ≤ len (fun _ => (1 : ℝ)) p := by
  have h1 := potential_le (l := fun _ : Edg m => (1 : ℝ)) (fun v => (φ v : ℝ))
    (fun e => by exact_mod_cast h e) p a b hp
  have h2 := potential_le (l := fun _ : Edg m => (1 : ℝ)) (fun v => -(φ v : ℝ))
    (fun e => by
      have := h e
      rw [abs_sub_comm] at this
      have h3 : |(φ ((fans m).ends e).2 : ℝ) - φ ((fans m).ends e).1| ≤ 1 := by exact_mod_cast this
      convert h3 using 2; ring) p a b hp
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The next fan is a different one. -/
theorem fan_next [NeZero m] (hm : 2 ≤ m) (i : Fin m) : i + 1 ≠ i := by
  intro h
  have : (1 : Fin m) = 0 := by simpa using h
  have h2 := congrArg Fin.val this
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h2
  omega

/-- With at least two fans, every path of a session has at least the length `dSes`. -/
theorem dSes_le [NeZero m] (hm : 2 ≤ m) (j : Ses m) {p : List (Edg m × Vtx m)}
    (hp : (fans m).IsPath ((fanSess m).src j) p ((fanSess m).dst j)) :
    (dSes j : ℝ) ≤ len (fun _ => 1) p := by
  have next : ∀ i : Fin m, i + 1 ≠ i := fan_next hm
  rcases j with ⟨s, k, ⟨⟨a, b⟩, hab⟩⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩
  · have h := len_of_potential (toC_step b s) hp.1
    refine le_trans ?_ h
    have hab' : a ≠ b := hab
    fin_cases k <;> simp [fanSess, sender, toC, dSes, hab']
  · refine le_trans ?_ (len_of_potential (toN_step i !s) hp.1)
    simp [fanSess, toN, dSes]
  · refine le_trans ?_ (len_of_potential (toV_step i) hp.1)
    simp [fanSess, toV, dSes]
  · refine le_trans ?_ (len_of_potential (toC_step i s) hp.1)
    simp [fanSess, toC, dSes]
  · refine le_trans ?_ (len_of_potential (toC_step i s) hp.1)
    simp [fanSess, toC, dSes, next i]

/-! ### Sums -/

/-- `m ≥ 1` is written as `h + 1` to avoid subtractions. -/
theorem exists_pred [NeZero m] : ∃ h, m = h + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩

/-- There are `6 m² + 2 m` sessions. -/
theorem card_ses [NeZero m] : Fintype.card (Ses m) = 6 * m ^ 2 + 2 * m := by
  have h := sum_ses (m := m) (M := ℕ) fun _ => 1
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, card_two, Fintype.card_bool,
    Fintype.card_fin] at h
  rw [h]
  obtain ⟨h, rfl⟩ := exists_pred (m := m)
  simp only [Nat.add_sub_cancel]
  ring

/-- There are `9 m + 2` vertices. -/
theorem card_vertices : Fintype.card (Vtx m) = 9 * m + 2 := by
  let g : Bool ⊕ (Fin m × Kind) → Vtx m := fun
    | .inl b => if b then .O else .Z
    | .inr (i, k) => .fan i k
  have hg : Function.Bijective g := by
    constructor
    · rintro ((_ | _) | ⟨i, k⟩) ((_ | _) | ⟨j, l⟩) h <;> simp_all [g]
    · rintro (_ | _ | ⟨i, k⟩)
      exacts [⟨.inl true, rfl⟩, ⟨.inl false, rfl⟩, ⟨.inr (i, k), rfl⟩]
  rw [← Fintype.card_of_bijective hg, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, show Fintype.card Kind = 9 by decide]
  ring

/-- There are `17 m + 1` edges. -/
theorem card_edges : Fintype.card (Edg m) = 17 * m + 1 := by
  have h := sum_edges (m := m) (M := ℕ) fun _ => 1
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_bool, Fintype.card_fin] at h
  rw [h]; ring

/-- The distances of the sessions sum to `4 m (6 m + 1)`. -/
theorem sum_dSes [NeZero m] : ∑ j : Ses m, dSes j = 4 * m * (6 * m + 1) := by
  rw [sum_ses]
  simp only [dSes, sum_const, card_univ, smul_eq_mul, card_two, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨h, rfl⟩ := exists_pred (m := m)
  simp only [Nat.add_sub_cancel]
  ring

/-- The total capacity. -/
theorem sum_fanCap [NeZero m] : ∑ e, fanCap m e = 24 * m ^ 2 + 3 * m + 2 := by
  rw [sum_edges]
  simp only [fanCap, sum_const, card_univ, smul_eq_mul, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨h, rfl⟩ := exists_pred (m := m)
  have e1 : 6 * (h + 1) - 1 = 6 * h + 5 := by omega
  have e2 : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
  have e3 : 3 * (h + 1) - 2 = 3 * h + 1 := by omega
  rw [e1, e2, e3, Nat.add_sub_cancel]
  ring

/-- The distance bound for routing. -/
theorem fan_route_le [NeZero m] (hm : 2 ≤ m) {r : ℝ}
    (h : RouteRate (fans m) (fanSess m) (fun e => fanCap m e) 1 r) :
    r ≤ 1 - (m - 2) / (4 * m * (6 * m + 1)) := by
  have h1 := Routable.weighted h (l := fun _ => 1) (fun _ => zero_le_one)
    (d := fun j => (dSes j : ℝ)) (fun _ => Nat.cast_nonneg _) (fun j p hp => dSes_le hm j hp)
  have e1 : ∑ j : Ses m, (dSes j : ℝ) * (r * (1 : Ses m → ℝ) j) = 4 * m * (6 * m + 1) * r := by
    have h2 : ((∑ j : Ses m, dSes j : ℕ) : ℝ) = 4 * m * (6 * m + 1) := by rw [sum_dSes]; push_cast; ring
    rw [← h2]; push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp
  have e2 : ∑ e, (1 : ℝ) * (fanCap m e : ℝ) = 24 * m ^ 2 + 3 * m + 2 := by
    simp only [one_mul]
    exact_mod_cast sum_fanCap (m := m)
  rw [e1, e2] at h1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 4 * m * (6 * m + 1) := by positivity
  have : 1 - ((m : ℝ) - 2) / (4 * m * (6 * m + 1)) = (24 * m ^ 2 + 3 * m + 2) / (4 * m * (6 * m + 1)) := by
    field_simp; ring
  rw [this, le_div_iff₀ hpos]
  linarith

/-! ### The cut around `C` -/

/-- The cut around the vertex `C` of the first fan has capacity `3 m - 1` and separates `3 m - 1`
sessions. -/
theorem fan_code_le [NeZero m] (hm : 2 ≤ m) {r : ℝ}
    (h : CodeRate (fans m) (fanSess m) (fun e => fanCap m e) 1 r) : r ≤ 1 := by
  have h1 := h.cut (fun v => v = .fan 0 (.C false))
  obtain ⟨n, rfl⟩ := exists_pred (m := m)
  have e1 : (∑ j with ¬ ((fanSess (n + 1)).src j = .fan 0 (.C false) ↔
      (fanSess (n + 1)).dst j = .fan 0 (.C false)), (1 : Ses (n + 1) → ℝ) j) = 3 * n + 2 := by
    rw [Finset.sum_filter, sum_ses]
    have h2 : ∀ (s : Bool) (k : Fin 3), (∑ e : Two (n + 1), if ¬ ((fanSess (n + 1)).src (.list s k e) =
        .fan 0 (.C false) ↔ (fanSess (n + 1)).dst (.list s k e) = .fan 0 (.C false)) then
        (1 : Ses (n + 1) → ℝ) (.list s k e) else 0) = if s = false then (n : ℝ) else 0 := by
      intro s k
      have := sum_two (m := n + 1) (M := ℝ) fun _ j => if j = 0 ∧ s = false then 1 else 0
      have e : ∀ e : Two (n + 1), (if ¬ ((fanSess (n + 1)).src (.list s k e) =
        .fan 0 (.C false) ↔ (fanSess (n + 1)).dst (.list s k e) = .fan 0 (.C false)) then
        (1 : Ses (n + 1) → ℝ) (.list s k e) else 0) = if e.1.2 = 0 ∧ s = false then 1 else 0 := by
        intro e
        fin_cases k <;> simp [fanSess, sender]
      rw [Finset.sum_congr rfl fun e' _ => e e', this]
      cases s
      · simp only [and_true, ite_true]
        have : ∀ i : Fin (n + 1), (∑ j : Fin (n + 1), if i ≠ j then (if j = 0 then (1 : ℝ) else 0) else 0) =
            if i = 0 then 0 else 1 := by
          intro i
          rw [Finset.sum_eq_single 0]
          · by_cases hi : i = 0 <;> simp [hi]
          · intro j _ hj; simp [hj]
          · simp
        simp only [this]
        rw [Finset.sum_ite, Finset.filter_ne']
        simp
      · simp
    simp only [h2]
    simp [fanSess, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.filter_eq']
    ring
  have e2 : (∑ e with (fans (n + 1)).Crosses (fun v => v = .fan 0 (.C false)) e,
      (fanCap (n + 1) e : ℝ)) = 3 * n + 2 := by
    rw [Finset.sum_filter, sum_edges]
    have c1 : ((3 * (n + 1) - 2 : ℕ) : ℝ) = 3 * n + 1 := by
      rw [show 3 * (n + 1) - 2 = 3 * n + 1 by omega]; push_cast; ring
    simp [fans, Net.Crosses, fanCap, Finset.sum_add_distrib, c1, Finset.filter_eq']
    ring
  rw [e1, e2] at h1
  have : (0 : ℝ) < 3 * n + 2 := by positivity
  nlinarith

end PlanarGap
