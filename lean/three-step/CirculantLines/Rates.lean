import CirculantLines.Exact
import CirculantLines.Capacity

namespace CirculantLines
open Line

theorem port_lengths {m : ℕ} (hm : 3 ≤ m) (d : ℤ) :
    good m d ↔ ∃ p : Port, d = (delay (m-2) p : ℤ) := by
  unfold good
  constructor
  · rintro (h|h|h)
    · exact ⟨.short,by simp [delay,h]⟩
    · exact ⟨.low,by simp [delay]; omega⟩
    · exact ⟨.high,by simp [delay]; omega⟩
  · rintro ⟨p,rfl⟩
    cases p <;> simp [delay] <;> omega

/-- The indexed messages use exactly the wrap pairs of the routing model. -/
theorem port_wraps {m : ℕ} (hm : 3 ≤ m) (p : Port) (j : ℤ) :
    let s := m-2
    let d : ℤ := delay s p
    (j ∈ ix m ∧ 3*(m:ℤ) ≤ j+d) ↔
    ∃ i : Fin (delay s p), j = (sink s p i : ℤ) ∧ j+d-3*m = i.val := by
  dsimp only
  have hn : sites (m-2) = 3*m := by unfold sites; omega
  have hd := bounds (m-2) p
  rw [mem_ix]
  constructor
  · rintro ⟨⟨lo,hi⟩,he⟩
    let i : Fin (delay (m-2) p) := ⟨(j+delay (m-2) p-3*m).toNat,by omega⟩
    have hx := (sink_bounds (m-2) p i).2.2
    refine ⟨i,?_⟩
    have h : (i.val:ℤ) = j+delay (m-2) p-3*m := by unfold i; simp only; omega
    omega
  · rintro ⟨i,hi,he⟩
    have hx := sink_bounds (m-2) p i
    omega

/-- Joint statement for every m in the paper. -/
theorem exact_rates {m : ℕ} (hm : 3 ≤ m) :
    (Feasible m (rate m) ∧ ∀ r : ℝ, Feasible m r → r ≤ rate m) ∧
    IsLUB (Line.rates (m-2)) 1 :=
  ⟨exact_routing (by exact_mod_cast hm), coding_supremum_m hm⟩

end CirculantLines
