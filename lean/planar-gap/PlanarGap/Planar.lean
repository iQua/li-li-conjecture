import PlanarGap.Network

/-!
# The network is planar

We give integer coordinates for all vertices and check that the straight edges do not cross.
-/

namespace PlanarGap

/-- A plane drawing with straight edges: distinct vertices have distinct positions, an edge contains
no vertices except its ends, and two edges meet only in a common end. -/
def Net.IsPlaneDrawing {V E : Type} (N : Net V E) (pos : V → ℝ × ℝ) : Prop :=
  Function.Injective pos ∧
  (∀ e v, pos v ∈ segment ℝ (pos (N.ends e).1) (pos (N.ends e).2) →
    v = (N.ends e).1 ∨ v = (N.ends e).2) ∧
  ∀ e f, e ≠ f → ∀ p ∈ segment ℝ (pos (N.ends e).1) (pos (N.ends e).2),
    p ∈ segment ℝ (pos (N.ends f).1) (pos (N.ends f).2) →
    ∃ v, (v = (N.ends e).1 ∨ v = (N.ends e).2) ∧ (v = (N.ends f).1 ∨ v = (N.ends f).2) ∧ p = pos v

/-- Twice the signed area of the triangle `a b c`. -/
def orient {R : Type} [CommRing R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The position with integer coordinates. -/
def cast (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

theorem orient_cast (a b c : ℤ × ℤ) : orient (cast a) (cast b) (cast c) = ((orient a b c : ℤ) : ℝ) := by
  simp [orient, cast]

/-- `c` and `d` lie strictly on the same side of the line through `a` and `b`. -/
def Same (a b c d : ℤ × ℤ) : Prop := 0 < orient a b c * orient a b d

/-- The segments from `w` to `a` and to `b` do not point in the same direction. -/
def Apart (w a b : ℤ × ℤ) : Prop :=
  orient w a b ≠ 0 ∨ (a.1 - w.1) * (b.1 - w.1) + (a.2 - w.2) * (b.2 - w.2) < 0

instance (a b c d : ℤ × ℤ) : Decidable (Same a b c d) := by unfold Same; infer_instance
instance (w a b : ℤ × ℤ) : Decidable (Apart w a b) := by unfold Apart; infer_instance

theorem mem_seg {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ p.1 = s * a.1 + t * b.1 ∧ p.2 = s * a.2 + t * b.2 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  exact ⟨s, t, hs, ht, hst, by simp, by simp⟩

theorem disjoint_of_same {a b c d : ℤ × ℤ} (h : Same a b c d) (p : ℝ × ℝ)
    (h1 : p ∈ segment ℝ (cast a) (cast b)) (h2 : p ∈ segment ℝ (cast c) (cast d)) : False := by
  obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := mem_seg h1
  obtain ⟨s', t', hs', ht', hst', e1', e2'⟩ := mem_seg h2
  have hp : orient (cast a) (cast b) p = 0 := by
    unfold orient; rw [e1, e2]
    have : s = 1 - t := by linarith
    subst this; ring
  have hp' : orient (cast a) (cast b) p =
      s' * orient (cast a) (cast b) (cast c) + t' * orient (cast a) (cast b) (cast d) := by
    unfold orient; rw [e1', e2']
    have : s' = 1 - t' := by linarith
    subst this; ring
  rw [hp, orient_cast, orient_cast] at hp'
  unfold Same at h
  have h' : (0 : ℝ) < ((orient a b c : ℤ) : ℝ) * ((orient a b d : ℤ) : ℝ) := by exact_mod_cast h
  set x : ℝ := ((orient a b c : ℤ) : ℝ)
  set y : ℝ := ((orient a b d : ℤ) : ℝ)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have := mul_nonneg hs' hx.le
    have := mul_nonneg ht' hy.le
    rcases hs'.lt_or_eq with h0 | h0
    · have := mul_pos h0 hx; linarith
    · have : t' = 1 := by linarith
      rw [← h0, this] at hp'; linarith
  · have := mul_nonneg hs' (neg_nonneg.mpr hx.le)
    have := mul_nonneg ht' (neg_nonneg.mpr hy.le)
    rcases hs'.lt_or_eq with h0 | h0
    · have := mul_pos h0 (neg_pos.mpr hx); linarith
    · have : t' = 1 := by linarith
      rw [← h0, this] at hp'; linarith

theorem meet_of_apart {w a b : ℤ × ℤ} (h : Apart w a b) (p : ℝ × ℝ)
    (h1 : p ∈ segment ℝ (cast w) (cast a)) (h2 : p ∈ segment ℝ (cast w) (cast b)) :
    p = cast w := by
  obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := mem_seg h1
  obtain ⟨s', t', hs', ht', hst', e1', e2'⟩ := mem_seg h2
  have hs1 : s = 1 - t := by linarith
  have hs2 : s' = 1 - t' := by linarith
  subst hs1 hs2
  -- `t (a - w) = t' (b - w)`
  have k1 : t * ((a.1 : ℝ) - w.1) = t' * ((b.1 : ℝ) - w.1) := by
    have : p.1 = p.1 := rfl
    simp only [cast] at e1 e1'
    linarith
  have k2 : t * ((a.2 : ℝ) - w.2) = t' * ((b.2 : ℝ) - w.2) := by
    simp only [cast] at e2 e2'
    linarith
  have ht0 : t * ((a.1 : ℝ) - w.1) = 0 ∧ t * ((a.2 : ℝ) - w.2) = 0 := by
    rcases h with h | h
    · have h' : ((orient w a b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
      have e : ((orient w a b : ℤ) : ℝ) =
          ((a.1 : ℝ) - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1) := by simp [orient]
      have hz : t * t' * ((orient w a b : ℤ) : ℝ) = 0 := by
        rw [e]
        linear_combination (t' * ((b.2 : ℝ) - w.2)) * k1 - (t' * ((b.1 : ℝ) - w.1)) * k2
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h') with h0 | h0
      · rw [h0]; simp
      · rw [h0, zero_mul] at k1 k2; exact ⟨k1, k2⟩
    · have h' : ((a.1 : ℝ) - w.1) * (b.1 - w.1) + (a.2 - w.2) * (b.2 - w.2) < 0 := by
        exact_mod_cast h
      have hsq : (t * ((a.1 : ℝ) - w.1)) ^ 2 + (t * ((a.2 : ℝ) - w.2)) ^ 2 =
          t * t' * (((a.1 : ℝ) - w.1) * (b.1 - w.1) + (a.2 - w.2) * (b.2 - w.2)) := by
        linear_combination (t * ((a.1 : ℝ) - w.1)) * k1 + (t * ((a.2 : ℝ) - w.2)) * k2
      have h3 := mul_nonneg ht ht'
      have h4 : t * t' * (((a.1 : ℝ) - w.1) * (b.1 - w.1) + (a.2 - w.2) * (b.2 - w.2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h3 h'.le
      have h5 := sq_nonneg (t * ((a.1 : ℝ) - w.1))
      have h6 := sq_nonneg (t * ((a.2 : ℝ) - w.2))
      exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith),
        pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)⟩
  refine Prod.ext ?_ ?_
  · rw [e1]; simp only [cast]; linarith [ht0.1]
  · rw [e2]; simp only [cast]; linarith [ht0.2]

/-- The integer test for two edges with ends `a, b` and `c, d`. -/
def Clear {V : Type} (pos : V → ℤ × ℤ) (a b c d : V) : Prop :=
  (a = c ∧ Apart (pos a) (pos b) (pos d)) ∨ (a = d ∧ Apart (pos a) (pos b) (pos c)) ∨
  (b = c ∧ Apart (pos b) (pos a) (pos d)) ∨ (b = d ∧ Apart (pos b) (pos a) (pos c)) ∨
  Same (pos a) (pos b) (pos c) (pos d) ∨ Same (pos c) (pos d) (pos a) (pos b)

instance {V : Type} [DecidableEq V] (pos : V → ℤ × ℤ) (a b c d : V) :
    Decidable (Clear pos a b c d) := by unfold Clear; infer_instance

/-- The integer tests give a plane drawing. -/
theorem drawing_of_test {V E : Type} {N : Net V E} (pos : V → ℤ × ℤ)
    (h1 : ∀ e f, e ≠ f → Clear pos (N.ends e).1 (N.ends e).2 (N.ends f).1 (N.ends f).2)
    (h2 : ∀ u v, pos u = pos v → u = v)
    (h3 : ∀ v e, v ≠ (N.ends e).1 → v ≠ (N.ends e).2 →
      ∃ f, f ≠ e ∧ (v = (N.ends f).1 ∨ v = (N.ends f).2)) :
    N.IsPlaneDrawing fun v => cast (pos v) := by
  have inj : Function.Injective fun v => cast (pos v) := by
    intro u v h
    apply h2
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [cast] at h1 h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  have meet : ∀ e f, e ≠ f →
      ∀ p ∈ segment ℝ (cast (pos (N.ends e).1)) (cast (pos (N.ends e).2)),
      p ∈ segment ℝ (cast (pos (N.ends f).1)) (cast (pos (N.ends f).2)) →
      ∃ v, (v = (N.ends e).1 ∨ v = (N.ends e).2) ∧
        (v = (N.ends f).1 ∨ v = (N.ends f).2) ∧ p = cast (pos v) := by
    intro e f hef p h4 h5
    rcases h1 e f hef with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h' | h'
    · exact ⟨_, .inl rfl, .inl h, meet_of_apart h' p h4 (h ▸ h5)⟩
    · exact ⟨_, .inl rfl, .inr h, meet_of_apart h' p h4 (by rw [segment_symm, h]; exact h5)⟩
    · exact ⟨_, .inr rfl, .inl h, meet_of_apart h' p (by rw [segment_symm]; exact h4) (h ▸ h5)⟩
    · exact ⟨_, .inr rfl, .inr h, meet_of_apart h' p (by rw [segment_symm]; exact h4)
        (by rw [segment_symm, h]; exact h5)⟩
    · exact (disjoint_of_same h' p h4 h5).elim
    · exact (disjoint_of_same h' p h5 h4).elim
  refine ⟨inj, ?_, meet⟩
  intro e v hv
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hv'⟩ := h3 v e hcon.1 hcon.2
  have hvf : cast (pos v) ∈
      segment ℝ (cast (pos (N.ends f).1)) (cast (pos (N.ends f).2)) := by
    rcases hv' with h | h <;> rw [← h]
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  obtain ⟨u, h4, _, h5⟩ := meet e f hf.symm _ hv hvf
  have : v = u := inj h5
  subst this
  rcases h4 with h | h
  · exact hcon.1 h
  · exact hcon.2 h

/-- Integer coordinates of the vertices. -/
def posZ (v : Fin 29) : ℤ × ℤ := Data.posT.getD v (0, 0)

/-- **Theorem 1, planarity.** The network has a plane drawing with straight edges. -/
theorem planar : ∃ pos : Fin 29 → ℝ × ℝ, net.IsPlaneDrawing pos :=
  ⟨_, drawing_of_test posZ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end PlanarGap
