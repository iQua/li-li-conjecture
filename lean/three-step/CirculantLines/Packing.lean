import CirculantLines.RoundBalance
import CirculantLines.Squares

namespace CirculantLines.Round
noncomputable section

/-- The charge is that of a batch of actual walks multiplied by the common
factor used in integer bookkeeping. The last argument counts weighted walks. -/
def Packed (m : ℤ) (U : Charge) (b : ℤ) : Prop :=
  ∃ V, WalkCount m V b ∧ ∀ p, U p = (factor m:ℝ) * V p

variable {m b c : ℤ} {U V : Charge}

theorem Packed.zero : Packed m (fun _ => 0) 0 :=
  ⟨_, WalkCount.zero, fun _ => by simp⟩

theorem Packed.join (a : Packed m U b) (a' : Packed m V c) :
    Packed m (fun p => U p + V p) (b+c) := by
  obtain ⟨W,hW,ew⟩ := a
  obtain ⟨Y,hY,ey⟩ := a'
  exact ⟨_, hW.join hY, fun p => by simp only [ew,ey,mul_add]⟩

theorem Packed.total {α : Type} {s : Finset α} {F : α → Charge}
    {count : α → ℤ} (h : ∀ i ∈ s, Packed m (F i) (count i)) :
    Packed m (fun p => ∑ i ∈ s, F i p) (∑ i ∈ s, count i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Packed.zero (m := m))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).join
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A weight of zero needs no walk. -/
def used (a : ℤ) : ℤ := if a = 0 then 0 else 1

theorem Packed.weight {a : ℤ} (hm : 5 ≤ m) (r : Trip m U)
    (ha : 0 ≤ a) (hd : factor m ∣ a) :
    Packed m (fun p => (a:ℝ)*U p) (used a) := by
  by_cases h : a = 0
  · simpa [h,used] using (Packed.zero (m := m))
  rw [used,ite_eq_right h]
  refine ⟨_, WalkCount.weight r (Int.ediv_nonneg ha (factor_pos hm).le), ?_⟩
  intro p
  have e : (factor m:ℝ) * ((a / factor m:ℤ):ℝ) = a := by
    exact_mod_cast Int.mul_ediv_cancel' hd
  rw [← mul_assoc,e]

def blocks (m i : ℤ) : Charge := fun p =>
  (f m i:ℝ) * ordinary m i p + (back m i:ℝ) * reversed m i p +
  (u m i:ℝ) * exchange m p (after m i 1) -
  (v m i:ℝ) * exchange m p (after m i m)

def blockCount (m i : ℤ) :=
  used (u m i) + used (mid m i) + used (v m i) + used (back m i)

theorem block_pack {i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Packed m (blocks m i) (blockCount m i) := by
  obtain ⟨lo,up⟩ := mem_ix.mp hi
  obtain ⟨_,_,_,hb,hz,_⟩ := weights m i hm lo up
  have a := Packed.weight hm (early_trip hm hi) (le_max_left _ _) (div_u m i)
  have b := Packed.weight hm (middle_trip hm hi) (mid_pos hm hi).le (div_mid m i)
  have c := Packed.weight hm (late_trip hm hi) (le_max_left _ _) (div_v m i)
  have d : Packed m (fun p => (back m i:ℝ)*reversed m i p) (used (back m i)) := by
    by_cases h : i+1 < 3*m
    · exact Packed.weight hm (reverse_trip hm hi h) hb (div_back m i)
    · simp only [hz.mpr (by omega), Int.cast_zero,zero_mul,used,ite_true]
      exact Packed.zero
  convert ((a.join b).join c).join d using 1 <;> try rfl
  funext p
  unfold blocks mid u v
  push_cast
  ring

/-- Total contribution from the first-row words. The short terms telescope. -/
theorem trace_sum {a : ℤ} (hm : 5 ≤ m) (t : ℕ) (ha : 0 ≤ a)
    (ht : a+t ≤ m-2) (p : Pay) :
    (∑ i ∈ ix m, (q m i:ℝ)*traceWord m (i+a) (List.replicate t 1 ++ [m+1,m+1]) p) =
    ∑ j ∈ ix m,
       ((((t:ℤ)*lap m + err m (j-a) - err m (j-(a+t)):ℤ):ℝ) * p 1 j +
       (↑(q m (before m j (a+t)) + q m (before m j (a+t+(m+1)))):ℝ) * p (m+1) j) := by
  induction t generalizing a with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,traceWord,add_zero,Nat.cast_zero,
      zero_mul,zero_add,sub_self,show ∀ i : ℤ, i+a+(m+1)=i+(a+(m+1)) from fun i => by ring,
      after_def, Int.cast_zero,Int.cast_add,mul_add,add_mul, Finset.sum_add_distrib]
    rw [reindex ha (by omega),reindex (by omega : 0 ≤ a+(m+1)) (by omega)]
  | succ t ih =>
    simp only [List.replicate_succ,List.cons_append,traceWord,
      show ∀ i : ℤ, i+a+1=i+(a+1) from fun i => by ring, after_def]
    conv_lhs =>
      enter [2,i]
      rw [mul_add]
    rw [Finset.sum_add_distrib,reindex ha (by omega),ih (by omega : 0 ≤ a+1) (by omega)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show a+(↑(t+1):ℤ)=a+1+t by omega]
    have hx : q m (before m j a) = lap m + err m (j-a) - err m (j-(a+1)) := by
      simp only [q,err_before',err_before,sub_add_eq_sub_sub]
    rw [hx]
    push_cast
    ring

def laps (m j : ℤ) : Charge := fun p =>
  (↑((m-2)*lap m + err m j - err m (j-(m-2))):ℝ)*p 1 j +
    (↑(q m (before m j (m-2)) + q m (before m j (2*m-1))):ℝ)*p (m+1) j

theorem lap_pack (hm : 5 ≤ m) :
    Packed m (fun p => ∑ i ∈ ix m, laps m i p) (∑ i ∈ ix m, used (q m i)) := by
  let t := (m-2).toNat
  have ht : (t:ℤ) = m-2 := Int.toNat_of_nonneg (by omega)
  let ds := List.replicate t (1:ℤ) ++ [m+1,m+1]
  have ok : ∀ d ∈ ds, good m d := by
    intro d hd
    simp [ds] at hd
    unfold good
    aesop
  have stop : ds.sum = 3*m := by
    simp [ds,List.sum_replicate,ht]
    ring
  have r := Packed.total (s := ix m) (count := fun i => used (q m i))
    (F := fun i p => (q m i:ℝ) * traceWord m i ds p)
    (fun i hi => Packed.weight hm (positiveTrip (by omega : 3 ≤ m) hi ok stop)
       (q_pos hm i).le (div_q m i))
  convert r using 1
  funext p
  have e := trace_sum hm t (by omega : (0:ℤ) ≤ 0) (by omega) p
  simp only [ht,add_zero,zero_add,sub_zero,show m-2+(m+1)=2*m-1 by omega] at e
  exact e.symm

/-- At each exchange site at most one of the two exchanged words is used.
There is no reversed word at the last site. -/
theorem support_bound (hm : 5 ≤ m) :
    (∑ i ∈ ix m, blockCount m i) + (∑ i ∈ ix m, used (q m i)) < 12*m := by
  have split (x : ℤ) : used (max 0 x) + used (max 0 (-x)) ≤ 1 := by
    unfold used
    split_ifs <;> omega
  have one (a : ℤ) : used a ≤ 1 := by unfold used; split <;> omega
  let count := fun i => used (max 0 (k m i)) + used (mid m i) +
    used (max 0 (-k m i)) + used (back m i) + used (q m i)
  have eq : (∑ i ∈ ix m, blockCount m i) + (∑ i ∈ ix m, used (q m i)) =
      ∑ i ∈ ix m, count i := by
    simp only [count,blockCount,u,v,Finset.sum_add_distrib]
    rw [rotate_sum (by omega : (0:ℤ) ≤ 1) (by omega) (fun i => used (max 0 (k m i))),
        rotate_sum (by omega : 0 ≤ m) (by omega) (fun i => used (max 0 (-k m i)))]
  rw [eq]
  calc
    _ < ∑ _i ∈ ix m, (4:ℤ) := by
      apply Finset.sum_lt_sum
      · intro i _
        unfold count
        linarith only [split (k m i),one (mid m i),one (back m i),one (q m i)]
      · refine ⟨3*m-1, mem_ix.mpr (by omega), ?_⟩
        have last : used (back m (3*m-1)) = 0 := by simp [used,back,wrap_d m hm]
        unfold count
        rw [last]
        linarith only [split (k m (3*m-1)),one (mid m (3*m-1)),one (q m (3*m-1))]
    _ = 12*m := by
      rw [Finset.sum_const,nsmul_eq_mul,ix,Int.card_Ico_of_le _ _ (by omega)]
      ring

end
end CirculantLines.Round
