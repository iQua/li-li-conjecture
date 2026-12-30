import CirculantLines.Primal
import CirculantLines.Small

namespace CirculantLines
noncomputable section

def rate (m : ℤ) : ℝ := if m < 5 then 1 else (P m:ℝ) / S m

/-- The maximum is attained over real combinations of finite walks. -/
theorem exact_routing {m : ℤ} (hm : 3 ≤ m) :
    Feasible m (rate m) ∧ ∀ r : ℝ, Feasible m r → r ≤ rate m := by
  unfold rate
  split
  · exact ⟨small hm (by omega),fun _ => at_most_one hm⟩
  · have hl : 5 ≤ m := by omega
    exact ⟨primal hl,fun _ => dual hl⟩

theorem unique_minimum {m : ℤ} (hm : 3 ≤ m) :
    (22:ℝ)/23 ≤ rate m ∧ (rate m = 22/23 ↔ m=7) := by
  unfold rate
  split
  · have h : m ≠ 7 := by omega
    norm_num [h]
  · have hl : 5 ≤ m := by omega
    obtain ⟨_,hs,_,_,hle,heq,_⟩ := params m hl
    have hs' : (0:ℝ) < S m := by exact_mod_cast hs
    have hp : (0:ℝ) < 23 := by norm_num
    rw [div_le_div_iff₀ hp hs',div_eq_div_iff hs'.ne' hp.ne']
    rw [mul_comm (P m:ℝ) 23,eq_comm (a := 23 * (P m:ℝ))]
    exact ⟨by exact_mod_cast hle,by exact_mod_cast heq⟩

end
end CirculantLines
