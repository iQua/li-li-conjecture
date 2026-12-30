import CirculantLines.Opening
import CirculantLines.Dual
import Mathlib.Tactic.NormNum

namespace CirculantLines
noncomputable section

def colour (m : ℤ) (p : Pay) (d : ℤ) := ∑ i ∈ ix m, p d i

private theorem aggregate {m h : ℤ} (hm : 3 ≤ m) {ds : List ℤ}
    (ok : ∀ d ∈ ds, good m d) (hh : 0 ≤ h) (stop : h + ds.sum = 3*m) (p : Pay) :
    (∑ i ∈ ix m, traceWord m (i+h) ds p) = (ds.map (colour m p)).sum := by
  induction ds generalizing h with
  | nil => simp [traceWord]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.sum_cons] at stop
    have hd := len hm ok.1
    have ht : 0 ≤ ds.sum := by
      apply List.sum_nonneg
      intro e he
      exact (len hm (ok.2 e he)).1.le
    simp only [traceWord, show ∀ i : ℤ, i+h+d=i+(h+d) from fun i => by ring,
      after_def, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [rotate_sum hh (by omega),ih ok.2 (by omega : 0 ≤ h+d) (by omega)]
    rfl

theorem translates {m : ℤ} (hm : 3 ≤ m) (ds : List ℤ) (ok : ∀ d ∈ ds, good m d)
    (stop : ds.sum = 3*m) : Routing m (fun p => (ds.map (colour m p)).sum) := by
  have a := Routing.total (s := ix m) (f := fun i => traceWord m i ds)
    (fun _ hi => positiveWord hm hi ok stop)
  convert a using 1
  funext p
  simpa only [add_zero] using
    (aggregate hm ok (le_refl 0 : (0:ℤ) ≤ 0) (by omega) p).symm

private theorem cover3 : Routing 3 (fun p => sumSlots 3 p) := by
  have a := translates (m := 3) (by decide) [1,4,4] (by norm_num [good]) (by decide)
  have b := translates (m := 3) (by decide) [1,2,2,4] (by norm_num [good]) (by decide)
  have c := translates (m := 3) (by decide) [1,1,1,2,4] (by norm_num [good]) (by decide)
  convert ((a.scale (a := 2/9) (by norm_num)).join (b.scale (a := 4/9)
    (by norm_num))).join (c.scale (a := 1/9) (by norm_num)) using 1
  funext p
  norm_num [sumSlots,colour,Finset.sum_add_distrib]
  ring

private theorem cover4 : Routing 4 (fun p => sumSlots 4 p) := by
  have a := translates (m := 4) (by decide) [1,1,5,5] (by norm_num [good]) (by decide)
  have b := translates (m := 4) (by decide) [3,3,3,3] (by norm_num [good]) (by decide)
  convert (a.scale (a := 1/2) (by norm_num)).join (b.scale (a := 1/4) (by norm_num)) using 1
  funext p
  norm_num [sumSlots,colour,Finset.sum_add_distrib]
  ring

theorem small {m : ℤ} (hm : 3 ≤ m) (hl : m ≤ 4) : Feasible m 1 := by
  have h : Routing m (fun p => sumSlots m p) := by
    rcases show m=3 ∨ m=4 by omega with h | h
    · exact h.symm ▸ cover3
    · exact h.symm ▸ cover4
  refine ⟨_,h,?_⟩
  intro d hd i hi
  have v : sumSlots m (probe d i) = 1 := by
    simpa using sum_atom hm hd hi (fun _ _ => 1)
  rw [v]
  split <;> exact le_rfl

/-- Displacement prices, with a negative entry on a wrap. -/
private def disp (m : ℤ) (r : ℝ) : Pay := fun d i =>
    if i+d < 3*m then (d:ℝ) else -r*((3*m-d:ℤ):ℝ)

private theorem disp_walk {m s t : ℤ} {W : Charge} (hm : 3 ≤ m) (w : Walk m s t W) :
    (t:ℝ)-s ≤ W (disp m 1) := by
  induction w with
  | stay => simp
  | @forward i d W _ hd hi he ih | @reverse i d W _ hd hi he ih =>
    have pos : (0:ℝ) < d := by exact_mod_cast (len hm hd).1
    simp only [disp,ite_eq_left he, Int.cast_add] at ih ⊢
    linarith

private theorem disp_nonneg {m : ℤ} {U : Charge} (hm : 3 ≤ m) (h : Routing m U) :
    0 ≤ U (disp m 1) := by
  induction h with
  | zero => exact le_rfl
  | @trip i d W hd hi hw w =>
    have c := disp_walk hm w
    change 0 ≤ disp m 1 d i + W (disp m 1)
    rw [disp,ite_eq_right (by omega : ¬i+d<3*m)]
    push_cast at c ⊢
    linarith
  | join _ _ u v => exact add_nonneg u v
  | scale _ ha h => exact mul_nonneg ha h

private theorem disp_negative {m : ℤ} (hm : 3 ≤ m) {r : ℝ} (hr : 1 < r) :
    sumSlots m (disp m r) < 0 := by
  have neg (d : ℤ) (hd : good m d) : (∑ i ∈ ix m, disp m r d i) < 0 := by
    have h := len hm hd
    have hi : (0:ℝ) < d := by exact_mod_cast h.1
    have lo : (0:ℝ) < ((3*m-d:ℤ):ℝ) := by
      exact_mod_cast (show 0 < 3*m-d by omega)
    unfold disp
    rw [slot_sum hm hd]
    have hn := mul_pos (mul_pos hi lo) (sub_pos.mpr hr)
    linarith
  unfold sumSlots
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_neg (add_neg (neg _ (Or.inl rfl)) (neg _ (Or.inr (Or.inl rfl))))
    (neg _ (Or.inr (Or.inr rfl)))

theorem at_most_one {m : ℤ} {r : ℝ} (hm : 3 ≤ m) (h : Feasible m r) : r ≤ 1 := by
  obtain ⟨U,u,cap⟩ := h
  have per (d : ℤ) (hd : good m d) (i : ℤ) (hi : i ∈ ix m) :
      disp m 1 d i * U (probe d i) ≤ disp m r d i := by
    have c := cap d hd i hi
    have h := len hm hd
    unfold disp
    split_ifs at c ⊢
    · have pos : (0:ℝ) < d := by exact_mod_cast h.1
      exact mul_le_of_le_one_right pos.le c
    · have pos : (0:ℝ) < ((3*m-d:ℤ):ℝ) := by exact_mod_cast (show 0 < 3*m-d by omega)
      linarith [mul_le_mul_of_nonneg_right c pos.le]
  have hprice : U (disp m 1) ≤ sumSlots m (disp m r) := by
    rw [← u.cost hm]
    unfold sumSlots
    apply Finset.sum_le_sum
    intro i hi
    exact add_le_add (add_le_add (per _ (Or.inl rfl) i hi)
      (per _ (Or.inr (Or.inl rfl)) i hi)) (per _ (Or.inr (Or.inr rfl)) i hi)
  by_contra! hr
  exact (disp_negative hm hr).not_ge ((disp_nonneg hm u).trans hprice)

end
end CirculantLines
