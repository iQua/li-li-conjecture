import CirculantLines.Differences

namespace CirculantLines
noncomputable section
variable {m : ℤ} {p : Pay}

def jump (m : ℤ) (p : Pay) := p 1 (3*m-1) - p 1 0

/-- The difference equations determine each entire block of costs. -/
theorem price_block (hm : 5 ≤ m) (h : TightPrice m p) {d : ℤ} (hd : good m d)
    {j : ℤ} (hj : j ∈ ix m) :
    p d j = if j+d < 3*m then p d 0 else p d 0 + jump m p := by
  have h0 : (0:ℤ) ∈ ix m := mem_ix.mpr ⟨by omega,by omega⟩
  have hn : 3*m-1 ∈ ix m := mem_ix.mpr ⟨by omega,by omega⟩
  have hd' := len (by omega : 3 ≤ m) hd
  have grad (i : ℤ) : liftCost m p d (i+1) - liftCost m p d i =
      liftCost m p 1 (i+d) - liftCost m p 1 i := by
    rcases hd with rfl|rfl|rfl
    · rfl
    · exact price_diff_L hm h i
    · exact price_diff_H hm h i
  let f (i : ℤ) := liftCost m p d i - (if i+d < 3*m then 0 else jump m p)
  have step (i : ℤ) (lo : 0 ≤ i) (hi : i+1 < 3*m) : f (i+1) = f i := by
    have e := grad i
    rw [price_short hm h i lo hi] at e
    unfold f
    rcases show i+d < 3*m-1 ∨ i+d = 3*m-1 ∨ 3*m ≤ i+d by omega with a|a|a
    · rw [price_short hm h (i+d) (by omega) (by omega)] at e
      rw [ite_eq_left (by omega : i+1+d < 3*m),ite_eq_left (by omega : i+d < 3*m)]
      linarith
    · rw [a, liftCost.eq hn,liftCost.eq h0] at e
      rw [ite_eq_right (by omega : ¬i+1+d < 3*m),ite_eq_left (by omega : i+d < 3*m)]
      unfold jump
      linarith
    · have t := lap_shift m p 1 (i+d-3*m)
      rw [show i+d-3*m+3*m=i+d by ring] at t
      rw [t,price_short hm h (i+d-3*m) (by omega) (by omega)] at e
      rw [ite_eq_right (by omega : ¬i+1+d < 3*m),ite_eq_right (by omega : ¬i+d < 3*m)]
      linarith
  have eq := first_up_to step j (mem_ix.mp hj).1 (mem_ix.mp hj).2
  unfold f at eq
  rw [liftCost.eq hj,liftCost.eq h0,ite_eq_left (by omega : 0+d < 3*m)] at eq
  split_ifs at eq ⊢ <;> linarith

private theorem type_total (hm : 5 ≤ m) (h : TightPrice m p) {d : ℤ} (hd : good m d) :
    (∑ i ∈ ix m, p d i) = 3*(m:ℝ)*p d 0 + (d:ℝ)*jump m p := by
  have e := Finset.sum_congr (s₁ := ix m) rfl (fun _ hi => price_block hm h hd hi)
  rw [e,slot_sum (by omega : 3 ≤ m) hd]
  push_cast
  ring

private theorem price_relations (hm : 5 ≤ m) (h : TightPrice m p) :
    p 1 0 + 2*p (m-1) 0 + p (m+1) 0 + jump m p = 0 ∧
    p 1 0 + p (m-1) 0 + 2*p (m+1) 0 + jump m p = 0 ∧
    ((m:ℝ)-2)*p 1 0 + 2*p (m+1) 0 + jump m p = 0 := by
  have a : good m (m-1) := Or.inr (Or.inl rfl)
  have b : good m (m+1) := Or.inr (Or.inr rfl)
  have mem (i : ℤ) (l : 0 ≤ i) (u : i < 3*m) : i ∈ ix m := mem_ix.mpr ⟨l,u⟩
  have ho := h.middle hm (mem 0 (by omega) (by omega))
  have hr := h.flip hm (i := 0) le_rfl (by omega)
  simp (disch := omega) only [ordinary,reversed,after,ite_eq_left,zero_add] at ho hr
  rw [price_block hm h a (mem 1 (by omega) (by omega)),
      price_block hm h b (mem m (by omega) (by omega)),
      price_block hm h a (mem (2*m+1) (by omega) (by omega))] at ho
  rw [price_block hm h a (mem (m+1) (by omega) (by omega)),
      price_block hm h b (mem (2*m) (by omega) (by omega))] at hr
  simp (disch := omega) only [ite_eq_left,ite_eq_right] at ho hr
  have hl := h.lap_zero hm
  rw [type_total hm h (Or.inl rfl), type_total hm h b] at hl
  push_cast at hl
  refine ⟨by linarith,by linarith,?_⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact (mul_eq_zero.mp (show (m:ℝ) * (((m:ℝ)-2)*p 1 0 + 2*p (m+1) 0 + jump m p) = 0
    by linarith only [hl])).resolve_left hp.ne'

/-- Every price functional attaining equality is a scalar multiple of the
explicit tariff, on all slots including wraps. -/
theorem price_rigidity (hm : 5 ≤ m) (h : TightPrice m p)
    (d : ℤ) (hd : good m d) (j : ℤ) (hj : j ∈ ix m) :
    p d j = p 1 0 * tariff m d j := by
  obtain ⟨o,r,l⟩ := price_relations hm h
  have a : p (m-1) 0 = ((m:ℝ)-3)*p 1 0 := by linarith
  have b : p (m+1) 0 = ((m:ℝ)-3)*p 1 0 := by linarith
  have c : jump m p = - (3*(m:ℝ)-8)*p 1 0 := by linarith
  rw [price_block hm h hd hj]
  rcases hd with rfl|rfl|rfl
  all_goals
    simp (disch := omega) only [tariff,unitPrice,demandPrice,ite_eq_right]
    split_ifs <;> push_cast <;> first | ring1 | linarith

end
end CirculantLines
