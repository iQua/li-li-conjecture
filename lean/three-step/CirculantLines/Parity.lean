import CirculantLines.Batch
import CirculantLines.Dual

/-!
The sharp lower bound on a common denominator. Equality in the price
inequality fixes every slot load. At site zero the excess of physical
over demand traffic is even for every integral combination of trips.
-/
namespace CirculantLines
noncomputable section

/-- At the optimum the tariff vanishes and every slot is tight. -/
theorem saturated_and_tight {m : ℤ} {C : ℝ} {U : Charge}
    (hm : 5 ≤ m) (u : Routing m U)
    (cap : ∀ d, good m d → ∀ i ∈ ix m,
      if i+d < 3*m then U (probe d i) ≤ C else C * P m / S m ≤ U (probe d i)) :
    U (tariff m) = 0 ∧ ∀ d, good m d → ∀ i ∈ ix m,
      U (probe d i) = if i+d < 3*m then C else C * P m / S m := by
  let r := (P m:ℝ) / S m
  let slack : Pay := fun d i => C * allowance m r d i - tariff m d i * U (probe d i)
  have pos (d : ℤ) : (0:ℝ) < unitPrice m d ∧ (0:ℝ) < demandPrice m d := by
    exact_mod_cast (show 0 < unitPrice m d ∧ 0 < demandPrice m d by
      unfold unitPrice demandPrice
      split <;> omega)
  have per (d : ℤ) (hd : good m d) (i : ℤ) (hi : i ∈ ix m) : 0 ≤ slack d i := by
    have c := cap d hd i hi
    rw [mul_div_assoc] at c
    change (if i+d < 3*m then U (probe d i) ≤ C else C * r ≤ U (probe d i)) at c
    unfold slack allowance tariff
    split_ifs at c ⊢
    · linarith only [mul_le_mul_of_nonneg_left c (pos d).1.le]
    · linarith only [mul_le_mul_of_nonneg_right c (pos d).2.le]
  have nonneg (i : ℤ) (hi : i ∈ ix m) :=
    add_nonneg (add_nonneg (per _ (Or.inl rfl) i hi)
      (per _ (Or.inr (Or.inl rfl)) i hi)) (per _ (Or.inr (Or.inr rfl)) i hi)
  have eq : sumSlots m slack + U (tariff m) = 0 := by
    have hs : (0:ℝ) < S m := by exact_mod_cast (params m hm).2.1
    rw [← u.cost (by omega : 3 ≤ m), ← sum_add]
    simp only [slack, sub_add_cancel]
    rw [sum_scale, total_allowance hm, show r * S m = (P m:ℝ) from
      div_mul_cancel₀ _ hs.ne', sub_self, mul_zero]
  have hz := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg nonneg)
    (tariff_nonneg hm u)).mp eq
  refine ⟨hz.2, ?_⟩
  intro d hd i hi
  have row := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hz.1 i hi
  have e : slack d i = 0 := by
    have a := per _ (Or.inl rfl) i hi
    have b := per _ (Or.inr (Or.inl rfl)) i hi
    have c := per _ (Or.inr (Or.inr rfl)) i hi
    rcases hd with rfl|rfl|rfl <;> linarith only [row,a,b,c]
  rw [mul_div_assoc]
  change U (probe d i) = if i+d < 3*m then C else C * r
  unfold slack allowance tariff at e
  split_ifs at e ⊢
  · apply mul_left_cancel₀ (pos d).1.ne'
    linarith only [e]
  · apply mul_left_cancel₀ (pos d).2.ne'
    linarith only [e]

private theorem integral_probe {m : ℤ} {U : Charge} (b : Batch m U) (d i : ℤ) :
    ∃ z : ℤ, U (probe d i) = (z:ℝ) := by
  have atom (e j : ℤ) : ∃ z : ℤ, probe d i e j = (z:ℝ) :=
    ⟨if e=d ∧ j=i then 1 else 0, by simp [probe]⟩
  have walk {s t : ℤ} {W : Charge} (w : Walk m s t W) :
      ∃ z : ℤ, W (probe d i) = (z:ℝ) := by
    induction w with
    | stay => exact ⟨0, by simp⟩
    | @forward j e W _ _ _ _ ih | @reverse j e W _ _ _ _ ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := atom e j
      exact ⟨x+y, by simp only [hx,hy,Int.cast_add]⟩
  induction b with
  | zero => exact ⟨0, by simp⟩
  | @trip j e W _ _ _ w =>
    obtain ⟨x,hx⟩ := atom e j
    obtain ⟨y,hy⟩ := walk w
    exact ⟨x+y, by simp only [hx,hy,Int.cast_add]⟩
  | join _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    exact ⟨x+y, by simp only [hx,hy,Int.cast_add]⟩
  | @scale U _ a _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨a*x, by simp only [hx,Int.cast_mul]⟩

private def mark (i : ℤ) : ℤ := if i=0 then 1 else 0

/-- Physical edges incident to zero count positively, wraps ending there negatively. -/
private def cutZero (m : ℤ) : Pay :=
  fun d i => (mark i:ℝ) - (mark (i+d-3*m):ℝ)

private theorem walk_cut {m s t : ℤ} {W : Charge} (hm : 5 ≤ m) (w : Walk m s t W) :
    ∃ k : ℤ, W (cutZero m) = (mark s:ℝ) - mark t + 2*(k:ℝ) := by
  induction w with
  | stay => exact ⟨0, by simp⟩
  | @forward i d W _ hd hi he ih =>
    obtain ⟨k,hk⟩ := ih
    have := len (by omega : 3 ≤ m) hd
    refine ⟨k,?_⟩
    simp only [hk,cutZero,show mark (i+d-3*m) = 0 by unfold mark; split <;> omega,
      show mark (i+d) = 0 by unfold mark; split <;> omega,Int.cast_zero]
    ring
  | @reverse i d W _ hd hi he ih =>
    obtain ⟨k,hk⟩ := ih
    have := len (by omega : 3 ≤ m) hd
    refine ⟨k + mark i,?_⟩
    simp only [hk,cutZero,show mark (i+d-3*m) = 0 by unfold mark; split <;> omega,
      show mark (i+d) = 0 by unfold mark; split <;> omega,Int.cast_zero,Int.cast_add]
    ring

private theorem batch_cut {m : ℤ} {U : Charge} (hm : 5 ≤ m) (b : Batch m U) :
    ∃ k : ℤ, U (cutZero m) = 2*(k:ℝ) := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | trip _ _ _ w =>
    obtain ⟨k,hk⟩ := walk_cut hm w
    refine ⟨k,?_⟩
    simp only [hk,cutZero]
    ring
  | join _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    refine ⟨x+y,?_⟩
    simp only [hx,hy,Int.cast_add,mul_add]
  | @scale U _ a _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨a*x,?_⟩
    simp only [hx,Int.cast_mul]
    ring

private theorem cut_sum {m : ℤ} {U : Charge} {C D : ℝ}
    (hm : 5 ≤ m) (u : Routing m U)
    (sat : ∀ d, good m d → ∀ i ∈ ix m,
      U (probe d i) = if i+d < 3*m then C else D) :
    U (cutZero m) = 3*(C-D) := by
  have type_sum (d : ℤ) (hd : good m d) :
      (∑ i ∈ ix m, cutZero m d i * U (probe d i)) = C-D := by
    have := len (by omega : 3 ≤ m) hd
    have h0 : 0 ∈ ix m := mem_ix.mpr (by omega)
    have hw : 3*m-d ∈ ix m := mem_ix.mpr (by omega)
    have split (i : ℤ) : cutZero m d i * U (probe d i) =
        (if i=0 then U (probe d i) else 0) -
        (if i=3*m-d then U (probe d i) else 0) := by
      simp [cutZero,mark,sub_mul,ite_mul,show i+d-3*m=0 ↔ i=3*m-d by omega]
    simp_rw [split]
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
      ite_eq_left h0,ite_eq_left hw,sat d hd _ h0,sat d hd _ hw,
      ite_eq_left (by omega : 0+d<3*m),ite_eq_right (by omega : ¬3*m-d+d<3*m)]
  rw [← u.cost (by omega : 3 ≤ m)]
  unfold sumSlots
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,type_sum _ (Or.inl rfl),
    type_sum _ (Or.inr (Or.inl rfl)),type_sum _ (Or.inr (Or.inr rfl))]
  ring

/-- Any integral routing at the fractional optimum has capacity divisible by
the denominator of (m-4)/S. This applies to arbitrary finite walks. -/
theorem denominator_necessary {m C : ℤ} (hm : 5 ≤ m) (hc : 0 < C)
    (h : WholeOptimal m C) : S m ∣ C * (m-4) := by
  obtain ⟨U,b,cap⟩ := h
  have sat := (saturated_and_tight hm b.routing cap).2
  have hw : 3*m-1 ∈ ix m := mem_ix.mpr (by omega)
  obtain ⟨D,hD⟩ := integral_probe b 1 (3*m-1)
  have hd := sat 1 (Or.inl rfl) _ hw
  rw [ite_eq_right (by omega : ¬3*m-1+1<3*m),hD] at hd
  obtain ⟨k,hk⟩ := batch_cut hm b
  rw [cut_sum hm b.routing sat,← hd] at hk
  have par : 3*(C-D) = 2*k := by exact_mod_cast hk
  have hs : (0:ℝ) < S m := by exact_mod_cast (params m hm).2.1
  have eq : D * S m = C * P m := by exact_mod_cast (eq_div_iff hs.ne').mp hd
  have e : C * (S m - P m) = (C-D) * S m := by linarith only [eq]
  rw [(params m hm).2.2.1] at e
  -- The excess C-D is positive and even. Its half is the desired quotient.
  have hg : 0 < C * (2*(m-4)) := mul_pos hc (by omega)
  rw [e] at hg
  have gap := pos_of_mul_pos_left hg (params m hm).2.1.le
  obtain ⟨q,_,half⟩ : ∃ q : ℤ, 0 < q ∧ C-D = 2*q :=
    ⟨k-(C-D), by omega, by omega⟩
  rw [half] at e
  exact ⟨q, by linarith only [e]⟩

end
end CirculantLines
