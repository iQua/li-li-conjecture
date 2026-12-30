import CirculantLines.Exact

namespace CirculantLines
noncomputable section

/-- On a physical slot p is the edge price. On a wrap it is the negative
demand distance. These hypotheses also cover any lower bound on distance
for which equality of the primal and dual values holds. -/
structure TightPrice (m : ℤ) (p : Pay) : Prop where
  valid : ∀ {U}, Routing m U → 0 ≤ U p
  tight : sumSlots m (fun d j => (bill m d j:ℝ)*p d j) = 0

variable {m : ℤ} {p : Pay}

private theorem split_zero (hm : 5 ≤ m) (h : TightPrice m p) :
    (∀ i ∈ ix m, squares m i p = 0) ∧
    (∑ i ∈ ix m, ((m:ℝ)-2)*p 1 i + ∑ i ∈ ix m, 2*p (m+1) i) = 0 := by
  have l := h.valid (lap_word hm)
  have a : ∀ i ∈ ix m, 0 ≤ squares m i p :=
    fun _ hi => h.valid (square_word hm hi)
  have h0 := (collected hm p).trans h.tight
  have e := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg a) l).mp h0
  refine ⟨(Finset.sum_eq_zero_iff_of_nonneg a).mp e.1,?_⟩
  have hl : (0:ℝ) < lap m := by exact_mod_cast (params m hm).2.2.2.2.2.2
  have t := e.2
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at t
  exact (mul_eq_zero.mp t).resolve_left hl.ne'

theorem TightPrice.lap_zero (h : TightPrice m p) (hm : 5 ≤ m) :
    ((m:ℝ)-2)*(∑ i ∈ ix m, p 1 i) + 2*(∑ i ∈ ix m, p (m+1) i) = 0 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact (split_zero hm h).2

private theorem squares_zero (hm : 5 ≤ m) (h : TightPrice m p) (i : ℤ) (hi : i ∈ ix m) :
    ordinary m i p = 0 ∧ (i+1 < 3*m → reversed m i p = 0) := by
  obtain ⟨lo,up⟩ := mem_ix.mp hi
  obtain ⟨hl,hc,hr,hb,hz,_⟩ := weights m i hm lo up
  have a := h.valid (early_word hm hi)
  have b := h.valid (middle_word hm hi)
  have c := h.valid (late_word hm hi)
  have d : 0 ≤ (back m i:ℝ) * reversed m i p := by
    by_cases he : i+1 < 3*m
    · exact mul_nonneg (by exact_mod_cast hb) (h.valid (reverse_word hm hi he))
    · simp only [hz.mpr (by omega),Int.cast_zero,zero_mul,le_refl]
  have hx : (0:ℝ) < centre m i := by exact_mod_cast hc
  have ha := mul_nonneg (show (0:ℝ) ≤ left m i by exact_mod_cast hl) a
  have hc' := mul_nonneg (show (0:ℝ) ≤ right m i by exact_mod_cast hr) c
  have eq := (split_zero hm h).1 i hi
  unfold squares at eq
  have z : (centre m i:ℝ) * ordinary m i p + (back m i:ℝ) * reversed m i p ≤ 0 := by
    unfold centre
    push_cast
    linarith
  have he := (add_eq_zero_iff_of_nonneg (mul_nonneg hx.le b) d).mp
    (le_antisymm z (add_nonneg (mul_nonneg hx.le b) d))
  refine ⟨(mul_eq_zero.mp he.1).resolve_left hx.ne',?_⟩
  intro hj
  have h0 : back m i ≠ 0 := fun h => by have := hz.mp h; omega
  exact (mul_eq_zero.mp he.2).resolve_left (by exact_mod_cast h0)

theorem TightPrice.middle (h : TightPrice m p) (hm : 5 ≤ m) {i : ℤ} (hi : i ∈ ix m) :
    ordinary m i p = 0 :=
  (squares_zero hm h i hi).1

theorem TightPrice.flip (h : TightPrice m p) (hm : 5 ≤ m) {i : ℤ}
    (lo : 0 ≤ i) (hi : i+1 < 3*m) : reversed m i p = 0 :=
  (squares_zero hm h i (mem_ix.mpr ⟨lo,by omega⟩)).2 hi

private theorem before_mem {j a : ℤ} (hj : j ∈ ix m) (ha : 0 ≤ a) (hb : a ≤ 3*m) :
    before m j a ∈ ix m := by
  rw [mem_ix] at hj ⊢
  unfold before
  split <;> omega

theorem TightPrice.swap_zero (h : TightPrice m p) (hm : 5 ≤ m) {j : ℤ} (hj : j ∈ ix m) :
    exchange m p j = 0 := by
  have e := before_mem hj (by omega : (0:ℤ) ≤ 1) (by omega)
  have l := before_mem hj (by omega : 0 ≤ m) (by omega)
  have x := h.valid (early_word hm e)
  have y := h.valid (late_word hm l)
  rw [h.middle hm e,after_before hj (by omega) (by omega)] at x
  rw [h.middle hm l,after_before hj (by omega) (by omega)] at y
  linarith

end
end CirculantLines
