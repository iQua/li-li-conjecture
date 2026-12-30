import CirculantLines.Complementarity

namespace CirculantLines
noncomputable section
variable {m : ℤ} {p : Pay}

/-- Periodic extension of the signed costs, with a residue for every integer. -/
def liftCost (m : ℤ) (p : Pay) (d j : ℤ) := p d (j % (3*m))

theorem liftCost.eq {j : ℤ} (hj : j ∈ ix m) (p : Pay) (d : ℤ) :
    liftCost m p d j = p d j := by
  rw [mem_ix] at hj
  rw [liftCost,Int.emod_eq_of_lt hj.1 hj.2]

private theorem mod_mem (hm : 5 ≤ m) (i : ℤ) : i % (3*m) ∈ ix m := by
  exact mem_ix.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

private theorem after_mod (hm : 5 ≤ m) {a : ℤ} (lo : 0 ≤ a) (hi : a ≤ 3*m) (i : ℤ) :
    after m (i % (3*m)) a = (i+a) % (3*m) := by
  have h := mem_ix.mp (mod_mem hm i)
  rw [← Int.emod_add_emod]
  unfold after
  split
  next he => exact (Int.emod_eq_of_lt (by omega) he).symm
  next he =>
    let v := i % (3*m)+a-3*m
    have e : v % (3*m) = v := Int.emod_eq_of_lt (by unfold v; omega) (by unfold v; omega)
    have h' : i % (3*m)+a = v+3*m := by unfold v; ring
    conv => rhs; rw [h',Int.add_emod_right,e]

private theorem om (hm : 5 ≤ m) (h : TightPrice m p) (j : ℤ) :
    liftCost m p 1 j + liftCost m p (m-1) (j+1) + liftCost m p (m+1) (j+m) +
    liftCost m p (m-1) (j+(2*m+1)) = 0 := by
  have e := h.middle hm (mod_mem hm j)
  unfold ordinary at e
  rw [after_mod hm (by omega) (by omega),after_mod hm (by omega) (by omega),
      after_mod hm (by omega) (by omega)] at e
  exact e

private theorem ex (hm : 5 ≤ m) (h : TightPrice m p) (j : ℤ) :
    liftCost m p (m+1) j + liftCost m p (m-1) (j+(m+1)) - liftCost m p (m-1) j -
    liftCost m p (m+1) (j+(m-1)) = 0 := by
  have e := h.swap_zero hm (mod_mem hm j)
  unfold exchange at e
  rw [after_mod hm (by omega) (by omega),after_mod hm (by omega) (by omega)] at e
  exact e

private theorem rev (hm : 5 ≤ m) (h : TightPrice m p) (i : ℤ)
    (lo : 0 ≤ i) (hi : i+1 < 3*m) :
    liftCost m p 1 i + liftCost m p (m+1) i + liftCost m p (m-1) (i+(m+1)) +
      liftCost m p (m+1) (i+2*m) = 0 := by
  have e := h.flip hm lo hi
  unfold reversed at e
  have e₁ := after_mod hm (by omega : 0 ≤ m+1) (by omega) i
  have e₂ := after_mod hm (by omega : 0 ≤ 2*m) (by omega) i
  have hi' := Int.emod_eq_of_lt lo (by omega : i < 3*m)
  rw [hi'] at e₁ e₂
  unfold liftCost
  rw [hi',← e₁,← e₂]
  exact e

theorem lap_shift (m : ℤ) (p : Pay) (d j : ℤ) :
    liftCost m p d (j+3*m) = liftCost m p d j := by
  simp only [liftCost, Int.add_emod_right]

theorem price_diff_L (hm : 5 ≤ m) (h : TightPrice m p) (j : ℤ) :
    liftCost m p (m-1) (j+1) - liftCost m p (m-1) j =
    liftCost m p 1 (j+(m-1)) - liftCost m p 1 j := by
  have a := om hm h (j+(m-1))
  have b := ex hm h (j+m)
  rw [show j+(m-1)+1=j+m by omega,
      show j+(m-1)+m=j+m+(m-1) by omega,
      show j+(m-1)+(2*m+1)=j+3*m by omega,lap_shift] at a
  rw [show j+m+(m+1)=j+(2*m+1) by omega] at b
  linarith [om hm h j]

theorem price_diff_H (hm : 5 ≤ m) (h : TightPrice m p) (j : ℤ) :
    liftCost m p (m+1) (j+1) - liftCost m p (m+1) j =
    liftCost m p 1 (j+(m+1)) - liftCost m p 1 j := by
  have a := om hm h (j+(m+1))
  have b := ex hm h (j+1)
  have c := ex hm h (j+(2*m+1))
  rw [show j+(m+1)+1=j+1+(m+1) by omega,
      show j+(m+1)+m=j+(2*m+1) by omega,
      show j+(m+1)+(2*m+1)=j+(2*m+1)+(m+1) by omega] at a
  rw [show j+1+(m-1)=j+m by omega] at b
  rw [show j+(2*m+1)+(m-1)=j+3*m by omega,lap_shift] at c
  linarith [om hm h j]

private theorem x_diff (hm : 5 ≤ m) (h : TightPrice m p) (i : ℤ)
    (lo : 0 ≤ i) (hi : i+2 < 3*m) :
    liftCost m p 1 (i+1) = liftCost m p 1 i := by
  have a := rev hm h (i+1) (by omega) (by omega)
  have b := price_diff_L hm h (i+(m+1))
  have c := price_diff_H hm h (i+2*m)
  rw [show i+1+(m+1)=i+(m+1)+1 by omega,show i+1+2*m=i+2*m+1 by omega] at a
  rw [show i+(m+1)+(m-1)=i+2*m by omega] at b
  rw [show i+2*m+(m+1)=i+1+3*m by omega,lap_shift] at c
  linarith [rev hm h i lo (by omega),price_diff_H hm h i]

theorem first_up_to {f : ℤ → ℝ} {b : ℤ}
    (step : ∀ i : ℤ, 0 ≤ i → i+1 < b → f (i+1) = f i) (j : ℤ)
    (lo : 0 ≤ j) (hi : j < b) : f j = f 0 := by
  lift j to ℕ using lo
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,step _ (by omega) (by omega)]
    apply ih
    omega

theorem price_short (hm : 5 ≤ m) (h : TightPrice m p) (i : ℤ)
    (lo : 0 ≤ i) (hi : i+1 < 3*m) :
    liftCost m p 1 i = liftCost m p 1 0 :=
  first_up_to (b := 3*m-1) (fun j hj he => x_diff hm h j hj (by omega)) i lo (by omega)

end
end CirculantLines
