import CirculantLines.Opening
import CirculantLines.Weights

namespace CirculantLines
noncomputable section

/-- Cost increment for replacing LH by HL at j. -/
def exchange (m : ℤ) (p : Pay) (j : ℤ) :=
  p (m+1) j + p (m-1) (after m j (m+1)) -
    p (m-1) j - p (m+1) (after m j (m-1))

def ordinary (m i : ℤ) : Charge := fun p =>
  p 1 i + p (m-1) (after m i 1) + p (m+1) (after m i m) +
    p (m-1) (after m i (2*m+1))

def reversed (m i : ℤ) : Charge := fun p =>
  p 1 i + p (m+1) i + p (m-1) (after m i (m+1)) +
    p (m+1) (after m i (2*m))

def squares (m i : ℤ) : Charge := fun p =>
  (front m i:ℝ) * ordinary m i p + (back m i:ℝ) * reversed m i p +
  (left m i:ℝ) * exchange m p (after m i 1) -
  (right m i:ℝ) * exchange m p (after m i m)

theorem after_twice {m i a b : ℤ} (_hm : 5 ≤ m) (hi : i ∈ ix m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 3*m) :
    after m (after m i a) b = after m i (a+b) := by
  rw [mem_ix] at hi
  unfold after
  split_ifs <;> omega

theorem middle_trip {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Trip m (ordinary m i) := by
  have h := positiveTrip (ds := [1,m-1,m+1,m-1]) (by omega : 3 ≤ m) hi
    (by simp [good]) (by simp; ring)
  convert h using 1
  funext p
  have h₁ := (mem_ix.mp hi).2
  simp only [ordinary,traceWord,ite_eq_left h₁,show i+1+(m-1)=i+m by ring,
    show i+m+(m+1)=i+(2*m+1) by ring,after_def]
  ring

theorem early_trip {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Trip m (fun p => ordinary m i p + exchange m p (after m i 1)) := by
  have h := positiveTrip (ds := [1,m+1,m-1,m-1]) (by omega : 3 ≤ m) hi
    (by simp [good]) (by simp; ring)
  convert h using 1
  funext p
  have h₁ := (mem_ix.mp hi).2
  simp only [ordinary,exchange,traceWord,ite_eq_left h₁,show i+1+(m+1)=i+(m+2) by ring,
    show i+(m+2)+(m-1)=i+(2*m+1) by ring,after_def]
  rw [after_twice hm hi (by omega) (by omega) (by omega),
      after_twice hm hi (by omega) (by omega) (by omega)]
  rw [show 1+(m+1)=m+2 by omega,show 1+(m-1)=m by omega]
  ring

theorem late_trip {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Trip m (fun p => ordinary m i p - exchange m p (after m i m)) := by
  have h := positiveTrip (ds := [1,m-1,m-1,m+1]) (by omega : 3 ≤ m) hi
    (by simp [good]) (by simp; ring)
  convert h using 1
  funext p
  have h₁ := (mem_ix.mp hi).2
  simp only [ordinary,exchange,traceWord,ite_eq_left h₁,show i+1+(m-1)=i+m by ring,
    show i+m+(m-1)=i+(2*m-1) by ring,after_def]
  rw [after_twice hm hi (by omega) (by omega) (by omega),
      after_twice hm hi (by omega) (by omega) (by omega)]
  rw [show m+(m+1)=2*m+1 by omega,show m+(m-1)=2*m-1 by omega]
  ring

theorem reverse_trip {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) (he : i+1 < 3*m) :
    Trip m (reversed m i) := by
  have h₀ := (mem_ix.mp hi).1
  have h₁ := (mem_ix.mp hi).2
  have pre := Walk.reverse (m := m) (d := 1) (i := i)
    (Walk.stay (i+1)) (Or.inl rfl) h₀ he
  have h := openWord (ds := [m+1,m-1,m+1]) (by omega : 3 ≤ m) (mem_ix.mpr ⟨by omega,he⟩) hi pre
    (by simp [good]) (by simp; ring)
  convert h using 1
  funext p
  simp only [reversed,traceWord,ite_eq_left h₁,show i+(m+1)+(m-1)=i+(2*m) by ring,after_def]
  ring

theorem middle_word {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Routing m (ordinary m i) :=
  (middle_trip hm hi).routing

theorem early_word {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Routing m (fun p => ordinary m i p + exchange m p (after m i 1)) :=
  (early_trip hm hi).routing

theorem late_word {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Routing m (fun p => ordinary m i p - exchange m p (after m i m)) :=
  (late_trip hm hi).routing

theorem reverse_word {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) (he : i+1 < 3*m) :
    Routing m (reversed m i) :=
  (reverse_trip hm hi he).routing

theorem square_word {m i : ℤ} (hm : 5 ≤ m) (hi : i ∈ ix m) :
    Routing m (squares m i) := by
  obtain ⟨lo,up⟩ := mem_ix.mp hi
  obtain ⟨hl,hc,hr,hb,hz,_⟩ := weights m i hm lo up
  have u := (early_word hm hi).scale (a := (left m i:ℝ)) (by exact_mod_cast hl)
  have v := (middle_word hm hi).scale (a := (centre m i:ℝ)) (by exact_mod_cast hc.le)
  have w := (late_word hm hi).scale (a := (right m i:ℝ)) (by exact_mod_cast hr)
  have t : Routing m (fun p => (back m i:ℝ) * reversed m i p) := by
    by_cases h : i+1 < 3*m
    · exact (reverse_word hm hi h).scale (by exact_mod_cast hb)
    · simp only [hz.mpr (by omega), Int.cast_zero,zero_mul]
      exact Routing.zero
  convert ((u.join v).join w).join t using 1
  funext p
  unfold squares centre
  push_cast
  ring

end
end CirculantLines
