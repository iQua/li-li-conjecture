import CirculantLines.Squares

namespace CirculantLines
noncomputable section

theorem after_before {m j h : ℤ} (hj : j ∈ ix m) (_hh : 0 ≤ h) (_hn : h ≤ 3*m) :
    after m (before m j h) h = j := by
  rw [mem_ix] at hj
  unfold after before
  split_ifs <;> omega

private theorem allocation {m : ℤ} (hm : 5 ≤ m) (p : Pay) :
    (∑ i ∈ ix m, squares m i p) =
    ∑ i ∈ ix m, ((front m i:ℝ)*ordinary m i p + (back m i:ℝ)*reversed m i p +
        (swap m i:ℝ)*exchange m p i) := by
  simp only [squares,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [reindex (by omega : (0:ℤ) ≤ 1) (by omega : 1 ≤ 3*m)
        (fun i => (left m i:ℝ)) (exchange m p),
      reindex (by omega : 0 ≤ m) (by omega : m ≤ 3*m)
        (fun i => (right m i:ℝ)) (exchange m p)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h : left m (before m j 1) - right m (before m j m) = swap m j := by
    unfold left right
    rw [after_before hj (by omega) (by omega),after_before hj (by omega) (by omega)]
    omega
  rw [← h]
  push_cast
  ring

private theorem shift {m h : ℤ} (hh : 0 ≤ h) (hn : h ≤ 3*m)
    (w : ℤ → ℤ) (p : ℤ → ℝ) :
    (∑ i ∈ ix m, (w i:ℝ) * p (after m i h)) =
    ∑ j ∈ ix m, (w (before m j h):ℝ) * p j :=
  reindex hh hn (fun i => (w i:ℝ)) p

set_option maxHeartbeats 1400000 in
theorem collected {m : ℤ} (hm : 5 ≤ m) (p : Pay) :
    (∑ i ∈ ix m, squares m i p) +
    (∑ i ∈ ix m, (lap m:ℝ)*(((m:ℝ)-2)*p 1 i + 2*p (m+1) i)) =
    sumSlots m (fun d j => (bill m d j:ℝ)*p d j) := by
  rw [allocation hm]
  simp only [ordinary,reversed,exchange,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [shift (by omega : (0:ℤ) ≤ 1) (by omega) (front m) (p (m-1)),
      shift (by omega : 0 ≤ m) (by omega) (front m) (p (m+1)),
      shift (by omega : 0 ≤ 2*m+1) (by omega) (front m) (p (m-1)),
      shift (by omega : 0 ≤ m+1) (by omega) (back m) (p (m-1)),
      shift (by omega : 0 ≤ 2*m) (by omega) (back m) (p (m+1)),
      shift (by omega : 0 ≤ m+1) (by omega) (swap m) (p (m-1)),
      shift (by omega : 0 ≤ m-1) (by omega) (swap m) (p (m+1))]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  unfold sumSlots
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨lo,hi⟩ := mem_ix.mp hj
  obtain ⟨hl,hh⟩ := balances m j hm lo hi
  have hx : front m j + back m j + (m-2)*lap m = bill m 1 j := by
    unfold front
    ring
  dsimp only
  rw [← hl,← hh,← hx]
  unfold balanceL balanceH
  push_cast
  ring

theorem scaled_routing {m : ℤ} (hm : 5 ≤ m) :
    Routing m (fun p => sumSlots m (fun d j => (bill m d j:ℝ)*p d j)) := by
  have a := Routing.total (s := ix m) (f := squares m) (fun _ hi => square_word hm hi)
  convert a.join (lap_word hm) using 1
  funext p
  exact (collected hm p).symm

/-- The explicit path flow after normalizing every physical capacity to one. -/
theorem primal {m : ℤ} (hm : 5 ≤ m) : Feasible m ((P m:ℝ) / S m) := by
  have ms : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ss : (0:ℝ) < S m := by exact_mod_cast (params m hm).2.1
  have hc : (0:ℝ) < (cap m:ℝ) := by
    unfold cap
    push_cast
    positivity
  have h := (scaled_routing hm).scale (a := (cap m:ℝ)⁻¹) (inv_nonneg.mpr hc.le)
  refine ⟨_, h, ?_⟩
  intro d hd i hi
  rw [sum_atom (by omega : 3 ≤ m) hd hi (fun e j => (bill m e j:ℝ))]
  unfold bill
  split_ifs
  · rw [inv_mul_cancel₀ hc.ne']
  · apply le_of_eq
    unfold req cap
    push_cast
    field_simp

end
end CirculantLines
