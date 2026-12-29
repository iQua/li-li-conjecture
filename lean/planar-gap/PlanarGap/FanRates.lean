import PlanarGap.FanCode

/-!
# Coding rates of the network with `m` fans

The code uses no edge more than its capacity allows. So it runs in rounds, and its rates approach one,
which is the bound of the cut around `C`.
-/

open Finset

namespace PlanarGap

variable {m : ℕ}

/-- Every fan receives lists from `m - 1` other fans. -/
theorem card_two_snd (j : Fin m) : #{e : Two m | e.1.2 = j} = m - 1 := by
  have := sum_two (m := m) (M := ℕ) fun _ b => if b = j then 1 else 0
  rw [Finset.card_filter, this]
  have h : ∀ i : Fin m, (∑ b, if i ≠ b then (if b = j then 1 else 0) else 0) =
      if i ≠ j then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
    simp
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.card_filter, Finset.filter_ne',
    Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

variable [NeZero m]

theorem card_pos : Fintype.card (Tr.Pos m) = m - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

theorem card_lists : Fintype.card {q : Fin 3 × Fin m // q ≠ (0, 0)} = 3 * m - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem card_next (j : Fin m) : #{i : Fin m | i + 1 = j} = 1 := by
  simp only [← eq_sub_iff_add_eq, Finset.filter_eq', mem_univ, ite_true, card_singleton]

variable {F : Type} [Field F]

/-- The code uses every edge at most to its capacity. -/
theorem fanCode_count (hm : 2 ≤ m) (e : Edg m) : (fanCode F hm).count e ≤ fanCap m e := by
  have h0 : (fanCode F hm).count e = ∑ t : Tr m, if t.edge = e then 1 else 0 := by
    unfold Code.count
    rw [Finset.card_filter]
    rfl
  have h1 := card_pos (m := m)
  have h2 := card_lists (m := m)
  rw [h0, Tr.sum_tr, sum_ses]
  obtain ⟨n, hn⟩ := exists_pred (m := m)
  rcases e with _ | i | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ <;>
    (try cases s) <;>
    simp [Tr.edge, Tr.zEdge, Tr.nEdge, Tr.viaEdge, fanCap, Fin.sum_univ_three, h1, h2, card_two_snd,
      card_next, Finset.sum_add_distrib, Finset.filter_eq'] <;>
    (try omega)
  have e1 : 3 * m - 1 = 3 * n + 2 := by omega
  have e2 : m - 1 = n := by omega
  rw [e1, e2, hn]
  apply le_of_eq; ring

/-- Over every field, a linear code delivers `n` symbols per session in `n + 3` rounds. -/
theorem fan_linear_code (F : Type) [Field F] (hm : 2 ≤ m) (n : ℕ) :
    ∃ P : Code (fans m) (fanSess m) F (fun _ => n), P.IsLinear ∧ P.InRounds (fanCap m) (n + 3) := by
  have h : ∃ P : Code (fans m) (fanSess m) F (fun _ => 1 * n), P.IsLinear ∧
      P.InRounds (fanCap m) (n + 3) :=
    ⟨(fanCode F hm).pipeline n, Code.repeated_linear (fanCode_linear hm) _ _ _ _,
      (fanCode F hm).pipeline_inRounds n (s := 4) (fanCode_stage hm) (fanCode_count hm)⟩
  have e : (fun _ : Ses m => 1 * n) = fun _ => n := funext fun _ => Nat.one_mul n
  rwa [e] at h

/-- The coding capacity is one, for arbitrary functions and alphabets. -/
theorem fan_round (hm : 2 ≤ m) : IsLUB {r | RoundRate (fans m) (fanSess m) (fanCap m) 1 r} 1 := by
  refine ⟨fun r hr => fan_code_le hm hr.codeRate, fun b hb => ?_⟩
  have h1 : CodeRate (fans m) (fanSess m) (fun e => fanCap m e) 1 1 :=
    ⟨2, _, fanCode (ZMod 2) hm, 1, le_refl _, one_pos, fun e => by
      rw [one_mul]; exact Nat.cast_le.mpr (fanCode_count (F := ZMod 2) hm e),
      fun j => by simp⟩
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨p, h2, h3⟩ := exists_between (max_lt hr zero_lt_one)
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) h2)
    (hb (roundRate_of_codeRate (fun _ => zero_le_one) h1 ((le_max_right _ _).trans h2.le) h3))

end PlanarGap
