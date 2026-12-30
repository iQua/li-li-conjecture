import CirculantLines.Batch

namespace CirculantLines

/-- Follow a positive word on the unrolled line. Only the interval [0,2n)
is used, where this formula is ordinary reduction modulo n. -/
def traceWord (m i : ℤ) : List ℤ → Charge
  | [] => fun _ => 0
  | d::ds => fun p => p d (if i < 3*m then i else i-3*m) + traceWord m (i+d) ds p

private theorem word_nonneg {m : ℤ} (hm : 3 ≤ m) {ds : List ℤ}
    (ok : ∀ d ∈ ds, good m d) : 0 ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at ok
    have hd := len hm ok.1
    rw [List.sum_cons]
    exact add_nonneg hd.1.le (ih ok.2)

private theorem suffix {m i e : ℤ} (hm : 3 ≤ m) (he : e < 3*m) (hi : 3*m ≤ i)
    {ds : List ℤ} (ok : ∀ d ∈ ds, good m d) (stop : i + ds.sum = e + 3*m) :
    Walk m (i-3*m) e (traceWord m i ds) := by
  induction ds generalizing i with
  | nil =>
    simp at stop
    rw [show i-3*m = e by omega]
    exact Walk.stay _
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.sum_cons] at stop
    have hd := len hm ok.1
    have ht := word_nonneg hm ok.2
    have fst := Walk.forward (Walk.stay (i-3*m)) ok.1 (by omega) (by omega)
    have tail := ih (i := i+d) (by omega) ok.2 (by omega)
    rw [show i+d-3*m = i-3*m+d by omega] at tail
    simpa only [traceWord,ite_eq_right (by omega : ¬ i < 3*m),zero_add] using fst.concat tail

/-- Cut at the unique wrap, concatenate the remaining suffix and prefix.
The initial walk may contain a reversed short edge. -/
theorem openWord {m i e : ℤ} (hm : 3 ≤ m) (he : e ∈ ix m) (hi : i ∈ ix m)
    {W : Charge} (pre : Walk m e i W)
    {ds : List ℤ} (ok : ∀ d ∈ ds, good m d) (stop : i + ds.sum = e + 3*m) :
    Trip m (fun p => W p + traceWord m i ds p) := by
  have he' := mem_ix.mp he
  induction ds generalizing i W with
  | nil =>
    have hi' := mem_ix.mp hi
    simp at stop
    omega
  | cons d ds ih =>
    have hi' := mem_ix.mp hi
    simp only [List.forall_mem_cons] at ok
    rw [List.sum_cons] at stop
    have hd := len hm ok.1
    simp only [traceWord,ite_eq_left hi'.2]
    by_cases h : i+d < 3*m
    · simpa only [add_assoc] using ih (mem_ix.mpr ⟨by omega,h⟩)
        (pre.forward ok.1 hi'.1 h) ok.2 (by omega)
    · have tail := suffix hm he'.2 (by omega : 3*m ≤ i+d) ok.2 (by omega)
      have r := Trip.mk ok.1 hi (by omega) (tail.concat pre)
      convert r using 1
      funext p
      ring

theorem positiveTrip {m i : ℤ} (hm : 3 ≤ m) (hi : i ∈ ix m)
    {ds : List ℤ} (ok : ∀ d ∈ ds, good m d) (stop : ds.sum = 3*m) :
    Trip m (traceWord m i ds) := by
  simpa using openWord hm hi hi (Walk.stay i) ok (by rw [stop])

theorem positiveWord {m i : ℤ} (hm : 3 ≤ m) (hi : i ∈ ix m)
    {ds : List ℤ} (ok : ∀ d ∈ ds, good m d) (stop : ds.sum = 3*m) :
    Routing m (traceWord m i ds) :=
  (positiveTrip hm hi ok stop).routing

/-- Rotate by h positions and pull the coefficient back by the inverse rotation. -/
theorem reindex {R : Type} [CommRing R] {m h : ℤ} (hh : 0 ≤ h) (hn : h ≤ 3*m) (w p : ℤ → R) :
    (∑ i ∈ ix m, w i * p (after m i h)) =
    ∑ j ∈ ix m, w (before m j h) * p j := by
  have l : ∀ i ∈ ix m, before m (after m i h) h = i := by
    intro i hi
    rw [mem_ix] at hi
    unfold before after
    split_ifs <;> omega
  refine Finset.sum_nbij' (fun i => after m i h) (fun j => before m j h) ?_ ?_ l ?_ ?_
  · intro i hi
    rw [mem_ix] at hi ⊢
    unfold after
    split_ifs <;> omega
  · intro j hj
    rw [mem_ix] at hj ⊢
    unfold before
    split_ifs <;> omega
  · intro j hj
    rw [mem_ix] at hj
    unfold before after
    split_ifs <;> omega
  · intro i hi; rw [l i hi]

theorem rotate_sum {R : Type} [CommRing R] {m h : ℤ} (hh : 0 ≤ h) (hn : h ≤ 3*m) (p : ℤ → R) :
    (∑ i ∈ ix m, p (after m i h)) = ∑ i ∈ ix m, p i := by
  simpa using reindex hh hn (fun _ => 1) p

theorem after_def (m i h : ℤ) :
    (if i+h < 3*m then i+h else i+h-3*m) = after m i h := rfl

private theorem lap_aggregate {m h : ℤ} (hm : 5 ≤ m) (k : ℕ) (hh : 0 ≤ h)
    (hk : h+k ≤ m-2) (p : Pay) :
    (∑ i ∈ ix m, traceWord m (i+h) (List.replicate k 1 ++ [m+1,m+1]) p) =
    ∑ i ∈ ix m, ((k:ℝ)*p 1 i + 2*p (m+1) i) := by
  induction k generalizing h with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,traceWord,add_zero,Nat.cast_zero,
      zero_mul,zero_add,show ∀ i : ℤ, i+h+(m+1)=i+(h+(m+1)) from fun i => by ring,
      after_def, Finset.sum_add_distrib,two_mul]
    rw [rotate_sum hh (by omega),rotate_sum (by omega : 0 ≤ h+(m+1)) (by omega)]
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,traceWord,
      show ∀ i : ℤ, i+h+1=i+(h+1) from fun i => by ring, after_def,Finset.sum_add_distrib]
    rw [rotate_sum hh (by omega),ih (by omega : 0 ≤ h+1) (by omega)]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

theorem lap_word {m : ℤ} (hm : 5 ≤ m) :
    Routing m (fun p => ∑ i ∈ ix m, ((↑(lap m):ℝ)*((↑m-2)*p 1 i + 2*p (m+1) i))) := by
  let count := (m-2).toNat
  have hc : (count : ℤ) = m-2 := Int.toNat_of_nonneg (by omega)
  let ds := List.replicate count (1:ℤ) ++ [m+1,m+1]
  have ok : ∀ d ∈ ds, good m d := by
    intro d hd
    simp [ds] at hd
    unfold good
    aesop
  have stop : ds.sum = 3*m := by
    simp [ds,List.sum_replicate,hc]; ring
  have r := Routing.total (s := ix m) (f := fun i => traceWord m i ds)
    (fun i hi => positiveWord (by omega : 3 ≤ m) hi ok stop)
  have hp := (params m hm).2.2.2.2.2.2
  have r' := r.scale (a := (lap m:ℝ)) (by exact_mod_cast hp.le)
  convert r' using 1
  funext p
  have e := lap_aggregate hm count (by omega : (0:ℤ) ≤ 0) (by omega) p
  have hc' : (count : ℝ) = (m:ℝ)-2 := by exact_mod_cast hc
  simp only [add_zero,hc',← Finset.mul_sum] at e ⊢
  congr 1
  exact e.symm

end CirculantLines
