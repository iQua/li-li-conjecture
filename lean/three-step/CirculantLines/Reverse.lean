import CirculantLines.Parity

/-!
Direction of traffic at equality in the price bound.  The first charge U counts
all traversals and the delivered demands as in Routing. The second charge V
counts only backward traversals of physical edges. A prefix cut computes V on
each short edge once backward long steps have been ruled out.
-/

namespace CirculantLines
noncomputable section

inductive OrientedWalk (m : ℤ) : ℤ → ℤ → Charge → Charge → Prop
  | stay (v : ℤ) : OrientedWalk m v v (fun _ => 0) (fun _ => 0)
  | forward {s i d : ℤ} {W V : Charge} (w : OrientedWalk m s i W V) (hd : good m d)
      (hi : 0 ≤ i) (he : i+d < 3*m) :
      OrientedWalk m s (i+d) (fun p => W p + p d i) V
  | reverse {s i d : ℤ} {W V : Charge} (w : OrientedWalk m s (i+d) W V) (hd : good m d)
      (hi : 0 ≤ i) (he : i+d < 3*m) :
      OrientedWalk m s i (fun p => W p + p d i) (fun p => V p + p d i)

inductive OrientedRouting (m : ℤ) : Charge → Charge → Prop
  | zero : OrientedRouting m (fun _ => 0) (fun _ => 0)
  | trip {i d : ℤ} {W V : Charge} (hd : good m d) (hi : i ∈ ix m) (hw : 3*m ≤ i+d)
      (w : OrientedWalk m (i+d-3*m) i W V) : OrientedRouting m (fun p => p d i + W p) V
  | join {U V U' V' : Charge} (u : OrientedRouting m U V) (v : OrientedRouting m U' V') :
      OrientedRouting m (fun p => U p + U' p) (fun p => V p + V' p)
  | scale {U V : Charge} (u : OrientedRouting m U V) {a : ℝ} (ha : 0 ≤ a) :
      OrientedRouting m (fun p => a * U p) (fun p => a * V p)

theorem OrientedWalk.erase {m s t : ℤ} {W V : Charge} (w : OrientedWalk m s t W V) :
    Walk m s t W := by
  induction w with
  | stay => exact .stay _
  | forward _ hd hi he ih => exact .forward ih hd hi he
  | reverse _ hd hi he ih => exact .reverse ih hd hi he

theorem OrientedRouting.erase {m : ℤ} {U V : Charge} (u : OrientedRouting m U V) :
    Routing m U := by
  induction u with
  | zero => exact .zero
  | trip hd hi hw w => exact .trip hd hi hw w.erase
  | join _ _ ih ig => exact .join ih ig
  | scale _ ha ih => exact .scale ih ha

theorem Walk.orient {m s t : ℤ} {W : Charge} (w : Walk m s t W) :
    ∃ V, OrientedWalk m s t W V := by
  induction w with
  | stay => exact ⟨_, .stay _⟩
  | forward _ hd hi he ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .forward h hd hi he⟩
  | reverse _ hd hi he ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .reverse h hd hi he⟩

theorem oriented_iff {m : ℤ} {U : Charge} :
    Routing m U ↔ ∃ V, OrientedRouting m U V := by
  refine ⟨?_, fun ⟨_, h⟩ => h.erase⟩
  intro u
  induction u with
  | zero => exact ⟨_, .zero⟩
  | trip hd hi hw w =>
    obtain ⟨_, h⟩ := w.orient
    exact ⟨_, .trip hd hi hw h⟩
  | join _ _ ih ig =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, g⟩ := ig
    exact ⟨_, .join h g⟩
  | scale _ ha ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .scale h ha⟩

private def side (i j : ℤ) : ℝ := if j ≤ i then 1 else 0

private def cutPrice (m i : ℤ) : Pay := fun d j =>
  side i j - side i (if j+d < 3*m then j+d else j+d-3*m)

private theorem OrientedWalk.cut {m s t : ℤ} {W V : Charge} (w : OrientedWalk m s t W V)
    (i : ℤ) : W (cutPrice m i) - 2 * V (cutPrice m i) = side i s - side i t := by
  induction w with
  | stay => simp
  | @forward j a W V _ _ _ he ih =>
    have hj : cutPrice m i a j = side i j - side i (j+a) := by simp [cutPrice,he]
    linarith only [ih, hj]
  | @reverse j a W V _ _ _ he ih =>
    have hj : cutPrice m i a j = side i j - side i (j+a) := by simp [cutPrice,he]
    linarith only [ih, hj]

private theorem OrientedRouting.cut {m : ℤ} {U V : Charge} (u : OrientedRouting m U V)
    (i : ℤ) : U (cutPrice m i) = 2 * V (cutPrice m i) := by
  induction u with
  | zero => simp
  | @trip j a W V _ _ hw w =>
    have hj : cutPrice m i a j = side i j - side i (j+a-3*m) := by
      simp [cutPrice, not_lt.mpr hw]
    linarith only [w.cut i, hj]
  | join _ _ ih ig => linarith only [ih, ig]
  | scale _ _ ih => simp only [ih]; ring

/-- Excess cost relative to travel at the maximum forward distance per unit
of price, scaled by m+1. A backward long step by itself costs at least
2m(m-3) in this measure. -/
private def excess (m s t : ℤ) (W : Charge) : ℝ :=
  ((m:ℝ)+1) * W (tariff m) - ((m:ℝ)-3) * ((t:ℝ) - s)

private theorem OrientedWalk.excess_bound {m s t : ℤ} {W V : Charge}
    (hm : 5 ≤ m) (w : OrientedWalk m s t W V) {p q : Pay}
    (pq : ∀ j : ℤ, 0 ≤ j → j+1 < 3*m → p 1 j = q 1 j) :
    0 ≤ excess m s t W ∧ (V p ≠ V q → 2*(m:ℝ)*(m-3) ≤ excess m s t W) := by
  have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
  induction w with
  | stay => simp [excess]
  | @forward j a W V _ hd _ he ih =>
    have step : excess m s j W ≤ excess m s (j+a) (fun p => W p + p a j) := by
      unfold excess
      simp only [show tariff m a j = (unitPrice m a:ℝ) by simp [tariff,he]]
      rcases hd with rfl|rfl|rfl <;>
        simp [unitPrice, show m-1 ≠ 1 by omega, show m+1 ≠ 1 by omega] <;> nlinarith
    exact ⟨ih.1.trans step, fun h => (ih.2 h).trans step⟩
  | @reverse j a W V _ hd hj he ih =>
    have step : excess m s (j+a) W ≤ excess m s j (fun p => W p + p a j) := by
      unfold excess
      simp only [show tariff m a j = (unitPrice m a:ℝ) by simp [tariff,he]]
      rcases hd with rfl|rfl|rfl <;>
        simp [unitPrice, show m-1 ≠ 1 by omega, show m+1 ≠ 1 by omega] <;> nlinarith
    refine ⟨ih.1.trans step, fun h => ?_⟩
    by_cases ha : a = 1
    · subst a
      exact (ih.2 (fun e => h (congrArg₂ (· + ·) e (pq j hj he)))).trans step
    have lb := ih.1
    unfold excess at lb ⊢
    simp only [show tariff m a j = (unitPrice m a:ℝ) by simp [tariff,he]]
    rcases Or.resolve_left hd ha with rfl|rfl <;>
      simp [unitPrice,ha] at lb ⊢ <;> nlinarith

private theorem OrientedRouting.agree {m : ℤ} {U V : Charge} (hm : 5 ≤ m)
    (u : OrientedRouting m U V) (ht : U (tariff m) = 0) {p q : Pay}
    (pq : ∀ j : ℤ, 0 ≤ j → j+1 < 3*m → p 1 j = q 1 j) : V p = V q := by
  induction u with
  | zero => rfl
  | @trip j a W V hd _ hw w =>
    by_contra h
    have lb := (w.excess_bound hm pq).2 h
    have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
    have eq : W (tariff m) = (demandPrice m a : ℝ) := by
      have hej : tariff m a j = -(demandPrice m a : ℝ) := by
        simp [tariff, not_lt.mpr hw]
      linarith only [ht, hej]
    unfold excess at lb
    rw [eq] at lb
    rcases hd with rfl|rfl|rfl <;>
      simp [demandPrice, show m-1 ≠ 1 by omega, show m+1 ≠ 1 by omega] at lb <;> nlinarith
  | join u v ih ig =>
    obtain ⟨h, g⟩ := (add_eq_zero_iff_of_nonneg
      (tariff_nonneg hm u.erase) (tariff_nonneg hm v.erase)).mp ht
    exact congrArg₂ (· + ·) (ih h) (ig g)
  | scale _ _ ih =>
    rcases mul_eq_zero.mp ht with h|h
    · simp [h]
    · simp only [ih h]

private theorem OrientedWalk.at_zero {m s t : ℤ} {W V : Charge} (w : OrientedWalk m s t W V) :
    V (fun _ _ => 0) = 0 := by
  induction w with
  | stay => rfl
  | forward _ _ _ _ ih => exact ih
  | reverse _ _ _ _ ih => simp [ih]

private theorem OrientedRouting.at_zero {m : ℤ} {U V : Charge} (u : OrientedRouting m U V) :
    V (fun _ _ => 0) = 0 := by
  induction u with
  | zero => rfl
  | trip _ _ _ w => exact w.at_zero
  | join _ _ ih ig => simp [ih,ig]
  | scale _ _ ih => simp [ih]

/-- At the optimum there are no backward traversals of long edges. -/
theorem no_reverse_long {m a j : ℤ} {C : ℝ} {U V : Charge}
    (hm : 5 ≤ m) (u : OrientedRouting m U V)
    (bounds : ∀ d, good m d → ∀ i ∈ ix m,
      if i+d < 3*m then U (probe d i) ≤ C else C * P m / S m ≤ U (probe d i))
    (ha : a ≠ 1) : V (probe a j) = 0 := by
  have ht := (saturated_and_tight hm u.erase bounds).1
  apply Eq.trans (u.agree hm ht (q := fun _ _ => 0) ?_) u.at_zero
  intro i _ _
  simp [probe, Ne.symm ha]

private theorem short_cut {m i : ℤ} {U V : Charge}
    (hm : 5 ≤ m) (u : OrientedRouting m U V) (ht : U (tariff m) = 0) :
    U (cutPrice m i) = 2 * V (probe 1 i) := by
  rw [u.cut i]
  congr 1
  apply u.agree hm ht
  intro j _ hj
  simp [cutPrice,side,hj,probe]
  split_ifs <;> first | norm_num; done | omega

/-- The two intervals consist of the physical edges and the demands of
one given length crossing a prefix cut. They have the same cardinality. -/
private theorem cut_slots {m i a : ℤ} {C R : ℝ} {U : Charge} (hm : 5 ≤ m)
    (ha : good m a) (hi : 0 ≤ i) (hi' : i+1 < 3*m)
    (sat : ∀ j ∈ ix m, U (probe a j) = if j+a < 3*m then C else R) :
    (∑ j ∈ ix m, cutPrice m i a j * U (probe a j)) =
    (min a (min (i+1) (3*m-1-i)) : ℤ) * (C - R) := by
  have hlo : 0 < a := (len (by omega) ha).1
  have hhi : 2*a ≤ 3*m := by unfold good at ha; omega
  let A := Finset.Ico (max 0 (i+1-a)) (min (i+1) (3*m-a))
  let B := Finset.Ico (max (3*m-a) (i+1)) (min (3*m) (3*m-a+i+1))
  have aSub : A ⊆ ix m := by
    intro j hj
    rw [mem_ix]
    simp only [A, Finset.mem_Ico] at hj
    omega
  have bSub : B ⊆ ix m := by
    intro j hj
    rw [mem_ix]
    simp only [B, Finset.mem_Ico] at hj
    omega
  have cardA : (A.card:ℤ) = min a (min (i+1) (3*m-1-i)) := by
    unfold A
    rw [Int.card_Ico_of_le _ _ (by omega)]
    omega
  have cardB : (B.card:ℤ) = min a (min (i+1) (3*m-1-i)) := by
    unfold B
    rw [Int.card_Ico_of_le _ _ (by omega)]
    omega
  have each (j : ℤ) (hj : j ∈ ix m) :
      cutPrice m i a j * U (probe a j) =
      (if j ∈ A then C else 0) - (if j ∈ B then R else 0) := by
    rw [sat j hj]
    rw [mem_ix] at hj
    by_cases h : j+a < 3*m
    · have hb : j ∉ B := by simp only [B, Finset.mem_Ico]; omega
      have ea : j ∈ A ↔ j ≤ i ∧ i < j+a := by simp only [A, Finset.mem_Ico]; omega
      simp only [cutPrice, side, h, ite_true, ite_eq_right hb, ea]
      split_ifs <;> first | omega | ring
    · have ha : j ∉ A := by simp only [A, Finset.mem_Ico]; omega
      have eb : j ∈ B ↔ i < j ∧ j+a-3*m ≤ i := by simp only [B, Finset.mem_Ico]; omega
      simp only [cutPrice, side, ite_eq_right h, ite_eq_right ha, eb]
      split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib,
    Finset.sum_ite_mem _ _ (fun _ => C), Finset.sum_ite_mem _ _ (fun _ => R),
    Finset.inter_eq_right.mpr aSub, Finset.inter_eq_right.mpr bSub, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Int.cast_natCast A.card,
    ← Int.cast_natCast B.card,
    cardA, cardB, mul_sub]

/-- If the common rate is P/S at capacity C, the backward amount at a
short edge is C(m-4)/S times its number of crossing demands. -/
theorem reverse_short {m i : ℤ} {C : ℝ} {U V : Charge}
    (hm : 5 ≤ m) (u : OrientedRouting m U V)
    (bounds : ∀ a, good m a → ∀ j ∈ ix m,
      if j+a < 3*m then U (probe a j) ≤ C else C * P m / S m ≤ U (probe a j))
    (hi : 0 ≤ i) (hi' : i+1 < 3*m) :
    V (probe 1 i) = C * ((m:ℝ) - 4) * d m i / S m := by
  obtain ⟨ht, sat⟩ := saturated_and_tight hm u.erase bounds
  have hcut := short_cut (i := i) hm u ht
  rw [← Routing.cost (by omega : 3 ≤ m) u.erase] at hcut
  have hsum : 2 * V (probe 1 i) = (d m i:ℝ) * (C - C * P m / S m) := by
    rw [← hcut, crossing m i hm hi (by omega)]
    unfold sumSlots
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      cut_slots hm (Or.inl rfl) hi hi' (sat 1 (Or.inl rfl)),
      cut_slots hm (Or.inr (Or.inl rfl)) hi hi' (sat (m-1) (Or.inr (Or.inl rfl))),
      cut_slots hm (Or.inr (Or.inr rfl)) hi hi' (sat (m+1) (Or.inr (Or.inr rfl)))]
    simp only [Int.cast_add, add_mul]
  have hs : (0:ℝ) < S m := by exact_mod_cast (params m hm).2.1
  have hg : (S m:ℝ) - P m = 2 * ((m:ℝ) - 4) := by exact_mod_cast (params m hm).2.2.1
  field_simp at hsum ⊢
  linear_combination hsum / 2 + C * (d m i:ℝ) * hg / 2

end
end CirculantLines
