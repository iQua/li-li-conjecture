import CirculantLines.Primal
import CirculantLines.Packing
import CirculantLines.Parity

namespace CirculantLines
noncomputable section

namespace Round

private theorem allocation {m : ℤ} (hm : 5 ≤ m) (p : Pay) :
    (∑ i ∈ ix m, blocks m i p) =
    ∑ i ∈ ix m, ((f m i:ℝ)*ordinary m i p + (back m i:ℝ)*reversed m i p +
        (k m i:ℝ)*exchange m p i) := by
  simp only [blocks,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [reindex (by omega : (0:ℤ) ≤ 1) (by omega : 1 ≤ 3*m)
        (fun i => (u m i:ℝ)) (exchange m p),
      reindex (by omega : 0 ≤ m) (by omega : m ≤ 3*m)
        (fun i => (v m i:ℝ)) (exchange m p)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h : u m (before m j 1) - v m (before m j m) = k m j := by
    unfold u v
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
theorem packed_cost {m : ℤ} (hm : 5 ≤ m) (p : Pay) :
    (∑ i ∈ ix m, blocks m i p) +
    (∑ i ∈ ix m, laps m i p) =
    sumSlots m (fun d j => (bill m d j:ℝ)*p d j) := by
  rw [allocation hm]
  simp only [ordinary,reversed,exchange,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [shift (by omega : (0:ℤ) ≤ 1) (by omega) (f m) (p (m-1)),
      shift (by omega : 0 ≤ m) (by omega) (f m) (p (m+1)),
      shift (by omega : 0 ≤ 2*m+1) (by omega) (f m) (p (m-1)),
      shift (by omega : 0 ≤ m+1) (by omega) (back m) (p (m-1)),
      shift (by omega : 0 ≤ 2*m) (by omega) (back m) (p (m+1)),
      shift (by omega : 0 ≤ m+1) (by omega) (k m) (p (m-1)),
      shift (by omega : 0 ≤ m-1) (by omega) (k m) (p (m+1))]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  unfold sumSlots
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [← balancedL hm hj,← balancedH hm hj,← balancedX m j]
  unfold preL preH laps
  push_cast
  ring

/-- Assemble integer paths whose scaled loads are exactly the prescribed targets. -/
theorem pack {m : ℤ} (hm : 5 ≤ m) :
    Packed m (fun p => sumSlots m (fun d j => (bill m d j:ℝ)*p d j))
      ((∑ i ∈ ix m, blockCount m i) + (∑ i ∈ ix m, used (q m i))) := by
  have t := Packed.total (s := ix m) (F := blocks m) (count := blockCount m)
    (fun _ hi => block_pack hm hi)
  convert t.join (lap_pack hm) using 1
  funext p
  exact (packed_cost hm p).symm

end Round

/-- Fewer than 12m weighted walks attain the optimum at the least capacity. -/
theorem sparse_minimum_packing {m : ℤ} (hm : 5 ≤ m) :
    ∃ U b, WalkCount m U b ∧ b < 12*m ∧ ∀ d, good m d → ∀ i ∈ ix m,
      if i+d < 3*m then U (probe d i) ≤ (minCap m:ℝ)
      else (minCap m:ℝ) * P m / S m ≤ U (probe d i) := by
  obtain ⟨U,hu,hU⟩ := Round.pack hm
  have he : (Round.factor m:ℝ) * minCap m = cap m := by
    exact_mod_cast (show Round.factor m * minCap m = cap m by
      unfold Round.factor cap
      rw [mul_assoc,Round.minCap_mul])
  have hf : (0:ℝ) < Round.factor m := by exact_mod_cast Round.factor_pos hm
  have hs : (0:ℝ) < S m := by exact_mod_cast (params m hm).2.1
  refine ⟨U,_,hu,Round.support_bound hm,?_⟩
  intro d hd i hi
  have hw := hU (probe d i)
  dsimp only at hw
  rw [sum_atom (by omega : 3 ≤ m) hd hi (fun e j => (bill m e j:ℝ))] at hw
  unfold bill at hw
  split_ifs at hw ⊢
  · exact le_of_eq (mul_left_cancel₀ hf.ne' (hw.symm.trans he.symm))
  · apply le_of_eq
    apply mul_left_cancel₀ hf.ne'
    rw [← hw,← mul_div_assoc,← mul_assoc,he]
    apply (div_eq_iff hs.ne').mpr
    unfold req cap
    push_cast
    ring

/-- Integral attainment at the sharp common denominator. -/
theorem minimum_packing {m : ℤ} (hm : 5 ≤ m) : WholeOptimal m (minCap m) := by
  obtain ⟨U,_,hc,_,h⟩ := sparse_minimum_packing hm
  exact ⟨U,hc.batch,h⟩

theorem WholeOptimal.multiple {m C t : ℤ} (h : WholeOptimal m C) (ht : 0 ≤ t) :
    WholeOptimal m (C*t) := by
  obtain ⟨U,hu,hw⟩ := h
  refine ⟨_,hu.scale ht,?_⟩
  intro d hd i hi
  have e := hw d hd i hi
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  push_cast
  split_ifs at e ⊢
  · rw [mul_comm (C:ℝ)]
    exact mul_le_mul_of_nonneg_left e ht'
  · rw [mul_comm (C:ℝ),mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left e ht'

/-- Sharp denominator theorem for all positive integer capacities. -/
theorem exact_denominator {m C : ℤ} (hm : 5 ≤ m) (hc : 0 < C) :
    WholeOptimal m C ↔ minCap m ∣ C := by
  constructor
  · exact fun h => Round.minCap_dvd (denominator_necessary hm hc h)
  · rintro ⟨t,rfl⟩
    exact (minimum_packing hm).multiple (pos_of_mul_pos_right hc (Round.minCap_pos hm).le).le

end
end CirculantLines
