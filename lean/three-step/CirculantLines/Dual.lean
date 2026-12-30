import CirculantLines.Network

namespace CirculantLines
noncomputable section

def unitPrice (m d : ℤ) := if d = 1 then 1 else m-3
def demandPrice (m d : ℤ) := if d = 1 then 3*m-9 else 2*m-5

/-- Negative on demands. Forward and reverse traversals use the same charge. -/
def tariff (m : ℤ) : Pay := fun d i =>
  if i+d < 3*m then (unitPrice m d:ℝ) else -(demandPrice m d:ℝ)

private def counts (m D : ℤ) (c : ℝ) : Prop :=
  ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ c = ((u+(m-3)*v:ℤ):ℝ) ∧
    D ≤ u+(m+1)*v ∧ (u=0 → ∃ b : ℤ, D = (m-1)*v+2*b)

private theorem counts.add {m D d a : ℤ} {c : ℝ} (hm : 5 ≤ m) (h : counts m D c)
    (hd : good m d) (ha : a = d ∨ a = -d) :
    counts m (D+a) (c + (unitPrice m d:ℝ)) := by
  obtain ⟨u,v,hu,hv,hc,hs,hp⟩ := h
  by_cases hd1 : d=1
  · clear hp
    refine ⟨u+1,v, by omega,hv,?_,by omega,by omega⟩
    rw [hc,unitPrice,ite_eq_left hd1]
    push_cast
    ring
  · have hl : d=m-1 ∨ d=m+1 := Or.resolve_left hd hd1
    refine ⟨u,v+1,hu,by omega,?_,?_,?_⟩
    · rw [hc,unitPrice,ite_eq_right hd1]
      push_cast
      ring
    · have : a ≤ m+1 := by clear hp; omega
      linarith
    · intro hz
      obtain ⟨b,hb⟩ := hp hz
      rcases ha with ha | ha <;> rcases hl with hl | hl
      · exact ⟨b,by linarith⟩
      · exact ⟨b+1,by linarith⟩
      · exact ⟨b-(m-1),by linarith⟩
      · exact ⟨b-m,by linarith⟩

private theorem walk_counts {m s t : ℤ} {W : Charge} (hm : 5 ≤ m) (w : Walk m s t W) :
    counts m (t-s) (W (tariff m)) := by
  induction w with
  | stay =>
    refine ⟨0,0,by omega,by omega,by simp,by simp,fun _ => ⟨0,by simp⟩⟩
  | @forward i d W _ hd hi he ih =>
    rw [show i+d-s=i-s+d by omega]
    simpa only [tariff,ite_eq_left he] using ih.add hm hd (Or.inl rfl)
  | @reverse i d W _ hd hi he ih =>
    rw [show i-s=i+d-s+(-d) by omega]
    simpa only [tariff,ite_eq_left he] using ih.add hm hd (Or.inr rfl)

/-- The parity obstruction at two long steps, including signed walks. -/
private theorem counts.bound {m d : ℤ} {c : ℝ} (hm : 5 ≤ m)
    (hd : good m d) (h : counts m (3*m-d) c) : (demandPrice m d:ℝ) ≤ c := by
  obtain ⟨u,v,hu,hv,hc,hs,hp⟩ := h
  rw [hc]
  apply Int.cast_le.mpr
  have h3 (h : 3 ≤ v) : 3*m-9 ≤ u+(m-3)*v := by
    nlinarith [mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ v-3 by omega)]
  unfold demandPrice
  split
  next e =>
    by_cases h : 3 ≤ v
    · exact h3 h
    · linarith
  next e =>
    have hl : d=m-1 ∨ d=m+1 := Or.resolve_left hd e
    have hd' : d ≤ m+1 := by clear hp; omega
    rcases show v ≤ 1 ∨ v = 2 ∨ 3 ≤ v by omega with h|h|h
    · linarith
    · subst v
      have h1 : 1 ≤ u := by
        by_contra hc'
        obtain ⟨b,hb⟩ := hp (by omega)
        omega
      linarith
    · linarith [h3 h]

theorem tariff_nonneg {m : ℤ} {U : Charge} (hm : 5 ≤ m) (h : Routing m U) :
    0 ≤ U (tariff m) := by
  induction h with
  | zero => exact le_rfl
  | @trip i d W hd hi hw w =>
    have c := walk_counts hm w
    rw [show i-(i+d-3*m)=3*m-d by omega] at c
    have h := c.bound hm hd
    change 0 ≤ tariff m d i + W (tariff m)
    rw [tariff,ite_eq_right (by omega : ¬i+d<3*m)]
    linarith
  | join _ _ u v => exact add_nonneg u v
  | scale _ ha h => exact mul_nonneg ha h

def allowance (m : ℤ) (r : ℝ) : Pay := fun d i =>
  if i+d < 3*m then (unitPrice m d:ℝ) else -r*(demandPrice m d:ℝ)

theorem slot_sum {m d : ℤ} (hm : 3 ≤ m) (hd : good m d) (a b : ℝ) :
    (∑ i ∈ ix m, (if i+d < 3*m then a else b)) =
    ((3*m-d:ℤ):ℝ)*a + (d:ℝ)*b := by
  have h := len hm hd
  have ha : 0 ≤ 3*m-d := by omega
  have hb : 3*m-d ≤ 3*m := by omega
  have l : (∑ i ∈ Finset.Ico 0 (3*m-d), (if i+d < 3*m then a else b)) =
      ∑ _i ∈ Finset.Ico 0 (3*m-d), a := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [ite_eq_left (by omega : i+d < 3*m)]
  have u : (∑ i ∈ Finset.Ico (3*m-d) (3*m), (if i+d < 3*m then a else b)) =
      ∑ _i ∈ Finset.Ico (3*m-d) (3*m), b := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [ite_eq_right (by omega : ¬i+d < 3*m)]
  have cl : ((Finset.Ico 0 (3*m-d)).card:ℝ) = ((3*m-d:ℤ):ℝ) := by
    exact_mod_cast (show ((Finset.Ico 0 (3*m-d)).card:ℤ) = 3*m-d by
      rw [Int.card_Ico_of_le _ _ ha,sub_zero])
  have cu : ((Finset.Ico (3*m-d) (3*m)).card:ℝ) = (d:ℝ) := by
    exact_mod_cast (show ((Finset.Ico (3*m-d) (3*m)).card:ℤ) = d by
      rw [Int.card_Ico_of_le _ _ hb]; omega)
  unfold ix
  rw [← Finset.Ico_union_Ico_eq_Ico ha hb,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),l,u,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul,nsmul_eq_mul,cl,cu]

private theorem type_sum {m d : ℤ} (hm : 5 ≤ m) (hd : good m d) (r : ℝ) :
    (∑ i ∈ ix m, allowance m r d i) =
    ((3*m-d:ℤ):ℝ)*unitPrice m d - (d:ℝ)*r*demandPrice m d := by
  unfold allowance
  rw [slot_sum (by omega : 3 ≤ m) hd]
  ring

theorem total_allowance {m : ℤ} (hm : 5 ≤ m) (r : ℝ) :
    sumSlots m (allowance m r) = (P m:ℝ)-r*S m := by
  unfold sumSlots
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,type_sum hm (Or.inl rfl),
    type_sum hm (Or.inr (Or.inl rfl)),type_sum hm (Or.inr (Or.inr rfl))]
  simp (disch := omega) only [unitPrice,demandPrice,ite_eq_right,P,S]
  push_cast
  ring

/-- Upper bound for any finite real-weight routing, including nonsimple walks. -/
theorem dual {m : ℤ} {r : ℝ} (hm : 5 ≤ m) (h : Feasible m r) :
    r ≤ (P m:ℝ) / S m := by
  obtain ⟨U,u,cap⟩ := h
  have per (d : ℤ) (hd : good m d) (i : ℤ) (hi : i ∈ ix m) :
      tariff m d i * U (probe d i) ≤ allowance m r d i := by
    have c := cap d hd i hi
    unfold tariff allowance
    split_ifs at c ⊢
    · have pos : (0:ℝ) ≤ unitPrice m d := by
        exact_mod_cast (show 0 ≤ unitPrice m d by unfold unitPrice; split <;> omega)
      exact mul_le_of_le_one_right pos c
    · have pos : (0:ℝ) ≤ demandPrice m d := by
        exact_mod_cast (show 0 ≤ demandPrice m d by unfold demandPrice; split <;> omega)
      linarith [mul_le_mul_of_nonneg_right c pos]
  have hprice : U (tariff m) ≤ sumSlots m (allowance m r) := by
    rw [← u.cost (by omega : 3 ≤ m)]
    unfold sumSlots
    apply Finset.sum_le_sum
    intro i hi
    exact add_le_add (add_le_add (per _ (Or.inl rfl) i hi)
      (per _ (Or.inr (Or.inl rfl)) i hi)) (per _ (Or.inr (Or.inr rfl)) i hi)
  rw [total_allowance hm] at hprice
  have ss : (0:ℝ) < S m := by exact_mod_cast (params m hm).2.1
  apply (le_div_iff₀ ss).mpr
  linarith [tariff_nonneg hm u]

end
end CirculantLines
