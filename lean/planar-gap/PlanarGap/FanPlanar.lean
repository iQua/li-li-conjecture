import PlanarGap.Fans
import PlanarGap.Planar

/-!
# The network with `m` fans is planar

We draw one fan with integer coordinates in the region `0 < x < 2 (6 - |y|)`, with `Z` at `(0, 6)` and
`O` at `(0, -6)`. Fan `i` is the image of this drawing under the map `slide i`, which moves a point at
height `y` to the right by `2 i (6 - |y|)`. This map fixes `O` and `Z`, it is linear above and below the
line `y = 0`, and the images of the region for different `i` do not overlap.
-/

namespace PlanarGap

/-- Coordinates of the vertices of one fan. -/
def kindPos : Kind → ℤ × ℤ
  | .V => (6, 0)
  | .N false => (2, 0)
  | .N true => (10, 0)
  | .A false => (2, 2)
  | .A true => (6, 2)
  | .C false => (3, 1)
  | .C true => (7, 1)
  | .L false => (1, 3)
  | .L true => (5, 3)

/-- The drawing of one fan with `O` and `Z`. -/
def onePos : Vtx 1 → ℤ × ℤ
  | .O => (0, -6)
  | .Z => (0, 6)
  | .fan _ k => kindPos k

theorem one_planar : (fans 1).IsPlaneDrawing fun v => cast (onePos v) :=
  drawing_of_test onePos (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Move a point at height `y` to the right by `2 i (6 - |y|)`. -/
noncomputable def slide (i : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 2 * i * (6 - |p.2|), p.2)

theorem slide_inj (i : ℕ) : Function.Injective (slide i) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [slide] at h1 h2
  rw [h2] at h1
  exact Prod.ext (by linarith) h2

/-- The drawing of the network with `m` fans. -/
noncomputable def fanPos (m : ℕ) : Vtx m → ℝ × ℝ
  | .O => (0, -6)
  | .Z => (0, 6)
  | .fan i k => slide i (cast (kindPos k))

/-- The vertex of a single fan that corresponds to a vertex. -/
def fold {m : ℕ} : Vtx m → Vtx 1
  | .O => .O
  | .Z => .Z
  | .fan _ k => .fan 0 k

/-- The edge of a single fan that corresponds to an edge. -/
def foldE {m : ℕ} : Edg m → Edg 1
  | .OZ => .OZ
  | .VO _ => .VO 0
  | .NO s _ => .NO s 0
  | .AZ s _ => .AZ s 0
  | .AN s _ => .AN s 0
  | .AV s _ => .AV s 0
  | .CN s _ => .CN s 0
  | .CV s _ => .CV s 0
  | .LZ s _ => .LZ s 0
  | .LN s _ => .LN s 0

/-- The fan of an edge other than `OZ`. -/
def fanE {m : ℕ} : Edg m → Option (Fin m)
  | .OZ => none
  | .VO i => some i
  | .NO _ i => some i
  | .AZ _ i => some i
  | .AN _ i => some i
  | .AV _ i => some i
  | .CN _ i => some i
  | .CV _ i => some i
  | .LZ _ i => some i
  | .LN _ i => some i

/-- The segment between two points in the closed upper or lower half plane is mapped to a segment. -/
theorem slide_segment (i : ℕ) {a b p : ℝ × ℝ} (h : (0 ≤ a.2 ∧ 0 ≤ b.2) ∨ (a.2 ≤ 0 ∧ b.2 ≤ 0))
    (hp : p ∈ segment ℝ (slide i a) (slide i b)) : ∃ q ∈ segment ℝ a b, p = slide i q := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
  have hs1 : s = 1 - t := by linarith
  subst hs1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : 0 ≤ (1 - t) * a.2 + t * b.2 := add_nonneg (mul_nonneg hs h1) (mul_nonneg ht h2)
    refine Prod.ext ?_ ?_ <;>
      simp only [slide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
    ring
  · have h3 : (1 - t) * a.2 + t * b.2 ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs h1) (mul_nonpos_of_nonneg_of_nonpos ht h2)
    refine Prod.ext ?_ ?_ <;>
      simp only [slide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3]
    ring

variable {m : ℕ}

theorem fold_ends (e : Edg m) : ((fans 1).ends (foldE e)).1 = fold ((fans m).ends e).1 ∧
    ((fans 1).ends (foldE e)).2 = fold ((fans m).ends e).2 := by
  cases e <;> exact ⟨rfl, rfl⟩

/-- An edge of fan `i` is the image of the corresponding edge of the single fan. -/
theorem fanPos_edge {e : Edg m} {i : Fin m} (h : fanE e = some i) :
    fanPos m ((fans m).ends e).1 = slide i (cast (onePos ((fans 1).ends (foldE e)).1)) ∧
    fanPos m ((fans m).ends e).2 = slide i (cast (onePos ((fans 1).ends (foldE e)).2)) := by
  cases e <;> simp only [fanE, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    constructor <;> simp [fans, foldE, fanPos, onePos, slide, cast]

/-- Every edge of a single fan lies in the upper or in the lower half plane. -/
theorem one_half : ∀ e : Edg 1, e ≠ .OZ →
    (0 ≤ (onePos ((fans 1).ends e).1).2 ∧ 0 ≤ (onePos ((fans 1).ends e).2).2) ∨
    ((onePos ((fans 1).ends e).1).2 ≤ 0 ∧ (onePos ((fans 1).ends e).2).2 ≤ 0) := by decide +kernel

/-- The vertices of a single fan lie in the region. -/
theorem one_region : ∀ v : Vtx 1, (0 < (onePos v).1 ∧ (onePos v).1 < 2 * (6 - |(onePos v).2|)) ∨
    ((onePos v).1 = 0 ∧ |(onePos v).2| = 6) := by decide +kernel

/-- A point of an edge of fan `i` comes from a point `q` of the single fan. It lies strictly inside the
region or at height `±6`. -/
theorem point_of_edge {e : Edg m} {i : Fin m} (h : fanE e = some i) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (fanPos m ((fans m).ends e).1) (fanPos m ((fans m).ends e).2)) :
    ∃ q ∈ segment ℝ (cast (onePos ((fans 1).ends (foldE e)).1))
        (cast (onePos ((fans 1).ends (foldE e)).2)), p = slide i q ∧
      ((0 < q.1 ∧ q.1 < 2 * (6 - |q.2|)) ∨ (q.1 = 0 ∧ |q.2| = 6)) := by
  rw [(fanPos_edge h).1, (fanPos_edge h).2] at hp
  have he : foldE e ≠ .OZ := by cases e <;> simp [fanE, foldE] at h ⊢
  have hh := one_half (foldE e) he
  set a := onePos ((fans 1).ends (foldE e)).1 with ha
  set b := onePos ((fans 1).ends (foldE e)).2 with hb
  have ra : (0 < a.1 ∧ a.1 < 2 * (6 - |a.2|)) ∨ (a.1 = 0 ∧ |a.2| = 6) := one_region _
  have rb : (0 < b.1 ∧ b.1 < 2 * (6 - |b.2|)) ∨ (b.1 = 0 ∧ |b.2| = 6) := one_region _
  have hh' : (0 ≤ (cast a).2 ∧ 0 ≤ (cast b).2) ∨ ((cast a).2 ≤ 0 ∧ (cast b).2 ≤ 0) := by
    simp only [cast]; exact_mod_cast hh
  obtain ⟨q, hq, rfl⟩ := slide_segment i hh' hp
  refine ⟨q, hq, rfl, ?_⟩
  have ra' : (0 < (cast a).1 ∧ (cast a).1 < 2 * (6 - |(cast a).2|)) ∨
      ((cast a).1 = 0 ∧ |(cast a).2| = 6) := by simp only [cast]; exact_mod_cast ra
  have rb' : (0 < (cast b).1 ∧ (cast b).1 < 2 * (6 - |(cast b).2|)) ∨
      ((cast b).1 = 0 ∧ |(cast b).2| = 6) := by simp only [cast]; exact_mod_cast rb
  obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := mem_seg hq
  generalize cast a = u at *
  generalize cast b = w at *
  have hs1 : s = 1 - t := by linarith
  subst hs1
  -- a strict combination of points in the region
  have key : ∀ (x y x' y' : ℝ), ((0 < x ∧ x < 2 * (6 - y)) ∨ (x = 0 ∧ y = 6)) →
      ((0 < x' ∧ x' < 2 * (6 - y')) ∨ (x' = 0 ∧ y' = 6)) →
      (0 < (1 - t) * x + t * x' ∧ (1 - t) * x + t * x' < 2 * (6 - ((1 - t) * y + t * y'))) ∨
      ((1 - t) * x + t * x' = 0 ∧ (1 - t) * y + t * y' = 6) := by
    intro x y x' y' h1 h2
    rcases hs.lt_or_eq with h3 | h3 <;> rcases ht.lt_or_eq with h4 | h4
    · rcases h1 with ⟨a1, a2⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨rfl, rfl⟩
      · left; constructor <;> nlinarith
      · left; constructor <;> nlinarith
      · left; constructor <;> nlinarith
      · right; constructor <;> ring
    · rw [← h4]; simpa using h1
    · have : t = 1 := by linarith
      rw [this]; simpa using h2
    · exact absurd h3 (by linarith)
  rcases hh' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : 0 ≤ q.2 := by rw [e2]; exact add_nonneg (mul_nonneg hs h1) (mul_nonneg ht h2)
    rw [abs_of_nonneg h1] at ra'
    rw [abs_of_nonneg h2] at rb'
    rw [abs_of_nonneg h3, e1, e2]
    exact key _ _ _ _ ra' rb'
  · have h3 : q.2 ≤ 0 := by
      rw [e2]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs h1) (mul_nonpos_of_nonneg_of_nonpos ht h2)
    rw [abs_of_nonpos h1] at ra'
    rw [abs_of_nonpos h2] at rb'
    rw [abs_of_nonpos h3, e1, e2]
    have := key _ _ _ _ ra' rb'
    have e3 : -((1 - t) * u.2 + t * w.2) = (1 - t) * -u.2 + t * -w.2 := by ring
    rw [e3]
    exact this

/-- The regions of different fans meet only in `O` and `Z`. -/
theorem slide_eq {i j : ℕ} {q q' : ℝ × ℝ} (h : slide i q = slide j q')
    (hq : (0 < q.1 ∧ q.1 < 2 * (6 - |q.2|)) ∨ (q.1 = 0 ∧ |q.2| = 6))
    (hq' : (0 < q'.1 ∧ q'.1 < 2 * (6 - |q'.2|)) ∨ (q'.1 = 0 ∧ |q'.2| = 6)) :
    q = q' ∧ (i = j ∨ (q.1 = 0 ∧ |q.2| = 6)) := by
  have h1 := congrArg Prod.fst h
  have h2 : (slide i q).2 = (slide j q').2 := congrArg Prod.snd h
  change q.2 = q'.2 at h2
  simp only [slide] at h1
  rw [← h2] at h1 hq'
  rcases hq with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · rcases hq' with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · have hw : 0 < 6 - |q.2| := by linarith
      have hij : i = j := by
        rcases lt_trichotomy i j with h3 | h3 | h3
        · have h4 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h3
          have := mul_le_mul_of_nonneg_right h4 hw.le
          exfalso; nlinarith
        · exact h3
        · have h4 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h3
          have := mul_le_mul_of_nonneg_right h4 hw.le
          exfalso; nlinarith
      subst hij
      exact ⟨Prod.ext (by linarith) h2, .inl rfl⟩
    · exfalso; rw [b2] at a2; linarith
  · rw [a2] at h1
    exact ⟨Prod.ext (by linarith) h2, .inr ⟨a1, a2⟩⟩

/-- `O`, `Z` and the vertices of fan `i`. -/
def InFan (i : Fin m) (u : Vtx m) : Prop := u = .O ∨ u = .Z ∨ ∃ k, u = .fan i k

theorem inFan_ends {e : Edg m} {i : Fin m} (h : fanE e = some i) :
    InFan i ((fans m).ends e).1 ∧ InFan i ((fans m).ends e).2 := by
  cases e <;> simp only [fanE, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [InFan, fans]

theorem fold_inj {i : Fin m} {u v : Vtx m} (hu : InFan i u) (hv : InFan i v)
    (h : fold u = fold v) : u = v := by
  rcases hu with rfl | rfl | ⟨k, rfl⟩ <;> rcases hv with rfl | rfl | ⟨l, rfl⟩ <;>
    simp [fold] at h ⊢
  exact h

theorem pos_inFan {i : Fin m} {u : Vtx m} (hu : InFan i u) :
    fanPos m u = slide i (cast (onePos (fold u))) := by
  rcases hu with rfl | rfl | ⟨k, rfl⟩ <;> simp [fold, fanPos, onePos, slide, cast]

theorem foldE_inj {e f : Edg m} {i : Fin m} (he : fanE e = some i) (hf : fanE f = some i)
    (h : foldE e = foldE f) : e = f := by
  cases e <;> cases f <;> simp_all [fanE, foldE]

theorem cast_inj {a b : ℤ × ℤ} (h : cast a = cast b) : a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [cast] at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- A point of height `±6` on an edge of a fan is `O` or `Z`, and an end of the edge. -/
theorem apex_end {e : Edg m} {i : Fin m} (h : fanE e = some i) {q : ℝ × ℝ}
    (hq : q ∈ segment ℝ (cast (onePos ((fans 1).ends (foldE e)).1))
      (cast (onePos ((fans 1).ends (foldE e)).2))) (h0 : q.1 = 0 ∧ |q.2| = 6) :
    ∃ v : Vtx m, (v = .O ∨ v = .Z) ∧ (v = ((fans m).ends e).1 ∨ v = ((fans m).ends e).2) ∧
      fanPos m v = slide i q := by
  have main : ∀ v : Vtx m, (v = .O ∨ v = .Z) → cast (onePos (fold v)) = q →
      (v = ((fans m).ends e).1 ∨ v = ((fans m).ends e).2) ∧ fanPos m v = slide i q := by
    intro v hv hvq
    have hv' : InFan i v := hv.elim .inl fun h => .inr (.inl h)
    refine ⟨?_, by rw [pos_inFan hv', hvq]⟩
    rcases one_planar.2.1 (foldE e) (fold v) (by
      show cast (onePos (fold v)) ∈ _
      rw [hvq]; exact hq) with h1 | h1
    · rw [(fold_ends e).1] at h1; exact .inl (fold_inj hv' (inFan_ends h).1 h1)
    · rw [(fold_ends e).2] at h1; exact .inr (fold_inj hv' (inFan_ends h).2 h1)
  rcases eq_or_eq_neg_of_abs_eq h0.2 with h1 | h1
  · exact ⟨.Z, .inr rfl, main .Z (.inr rfl) (Prod.ext (by simp [cast, onePos, fold, h0.1])
      (by simp [cast, onePos, fold, h1]))⟩
  · exact ⟨.O, .inl rfl, main .O (.inl rfl) (Prod.ext (by simp [cast, onePos, fold, h0.1])
      (by simp [cast, onePos, fold, h1]))⟩

/-- Points of the edge `OZ` have the first coordinate zero. -/
theorem fst_of_OZ {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (fanPos m ((fans m).ends .OZ).1) (fanPos m ((fans m).ends .OZ).2)) :
    p.1 = 0 := by
  obtain ⟨s, t, -, -, -, e1, -⟩ := mem_seg hp
  rw [e1]; simp [fans, fanPos]

theorem fst_slide {i : ℕ} {q : ℝ × ℝ} (h : (slide i q).1 = 0)
    (hq : (0 < q.1 ∧ q.1 < 2 * (6 - |q.2|)) ∨ (q.1 = 0 ∧ |q.2| = 6)) : q.1 = 0 ∧ |q.2| = 6 := by
  rcases hq with ⟨a1, a2⟩ | hq
  · exfalso
    simp only [slide] at h
    have : 0 ≤ 2 * (i : ℝ) * (6 - |q.2|) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · exact hq

/-- **The network with `m` fans is planar.** -/
theorem fan_planar (m : ℕ) : (fans m).IsPlaneDrawing (fanPos m) := by
  have region : ∀ k : Kind, 0 < (cast (kindPos k)).1 ∧
      (cast (kindPos k)).1 < 2 * (6 - |(cast (kindPos k)).2|) := by
    intro k
    have : 0 < (kindPos k).1 ∧ (kindPos k).1 < 2 * (6 - |(kindPos k).2|) := by revert k; decide
    simp only [cast]; exact_mod_cast this
  have kinj : ∀ k l : Kind, kindPos k = kindPos l → k = l := by decide
  -- common points of two edges
  have meet : ∀ e f, e ≠ f →
      ∀ p ∈ segment ℝ (fanPos m ((fans m).ends e).1) (fanPos m ((fans m).ends e).2),
      p ∈ segment ℝ (fanPos m ((fans m).ends f).1) (fanPos m ((fans m).ends f).2) →
      ∃ v, (v = ((fans m).ends e).1 ∨ v = ((fans m).ends e).2) ∧
        (v = ((fans m).ends f).1 ∨ v = ((fans m).ends f).2) ∧ p = fanPos m v := by
    intro e f hef p h1 h2
    rcases he : fanE e with _ | i <;> rcases hf : fanE f with _ | j
    · exact absurd ((by cases e <;> simp_all [fanE] : e = .OZ).trans
        (by cases f <;> simp_all [fanE] : f = .OZ).symm) hef
    · obtain rfl : e = .OZ := by cases e <;> simp_all [fanE]
      obtain ⟨q, hq, rfl, hr⟩ := point_of_edge hf h2
      obtain ⟨v, hv, h3, h4⟩ := apex_end hf hq (fst_slide (fst_of_OZ h1) hr)
      exact ⟨v, hv, h3, h4.symm⟩
    · obtain rfl : f = .OZ := by cases f <;> simp_all [fanE]
      obtain ⟨q, hq, rfl, hr⟩ := point_of_edge he h1
      obtain ⟨v, hv, h3, h4⟩ := apex_end he hq (fst_slide (fst_of_OZ h2) hr)
      exact ⟨v, h3, hv, h4.symm⟩
    · obtain ⟨q, hq, rfl, hr⟩ := point_of_edge he h1
      obtain ⟨q', hq', h3, hr'⟩ := point_of_edge hf h2
      obtain ⟨rfl, h4⟩ := slide_eq h3 hr hr'
      rcases h4 with h4 | h4
      · obtain rfl : i = j := Fin.ext h4
        obtain ⟨v, h5, h6, h7⟩ := one_planar.2.2 (foldE e) (foldE f)
          (fun h => hef (foldE_inj he hf h)) q hq hq'
        rw [(fold_ends e).1, (fold_ends e).2] at h5
        rw [(fold_ends f).1, (fold_ends f).2] at h6
        have hE := inFan_ends he
        have hF := inFan_ends hf
        rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
        · exact ⟨_, .inl rfl, .inl (fold_inj hE.1 hF.1 (h5.symm.trans h6)),
            by rw [pos_inFan hE.1, ← h5, h7]⟩
        · exact ⟨_, .inl rfl, .inr (fold_inj hE.1 hF.2 (h5.symm.trans h6)),
            by rw [pos_inFan hE.1, ← h5, h7]⟩
        · exact ⟨_, .inr rfl, .inl (fold_inj hE.2 hF.1 (h5.symm.trans h6)),
            by rw [pos_inFan hE.2, ← h5, h7]⟩
        · exact ⟨_, .inr rfl, .inr (fold_inj hE.2 hF.2 (h5.symm.trans h6)),
            by rw [pos_inFan hE.2, ← h5, h7]⟩
      · obtain ⟨v, hv, h5, h6⟩ := apex_end he hq h4
        obtain ⟨v', hv', h7, h8⟩ := apex_end hf hq' h4
        have : v = v' := by
          have h9 : fanPos m v = fanPos m v' := by rw [h6, h8, h3]
          rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
          · rfl
          · have := congrArg Prod.snd h9; norm_num [fanPos] at this
          · have := congrArg Prod.snd h9; norm_num [fanPos] at this
          · rfl
        exact ⟨v, h5, this ▸ h7, h6.symm⟩
  have inj : Function.Injective (fanPos m) := by
    have side : ∀ (i : Fin m) (k : Kind) (y : ℝ), |y| = 6 → fanPos m (.fan i k) ≠ (0, y) := by
      intro i k y hy h
      have h1 := fst_slide (i := i) (q := cast (kindPos k)) (congrArg Prod.fst h) (.inl (region k))
      have := (region k).1
      rw [h1.1] at this
      exact lt_irrefl _ this
    rintro (_ | _ | ⟨i, k⟩) (_ | _ | ⟨j, l⟩) h
    · rfl
    · have := congrArg Prod.snd h; norm_num [fanPos] at this
    · exact absurd h.symm (side j l (-6) (by norm_num))
    · have := congrArg Prod.snd h; norm_num [fanPos] at this
    · rfl
    · exact absurd h.symm (side j l 6 (by norm_num))
    · exact absurd h (side i k (-6) (by norm_num))
    · exact absurd h (side i k 6 (by norm_num))
    · obtain ⟨h1, h2⟩ := slide_eq h (.inl (region k)) (.inl (region l))
      have hk := kinj _ _ (cast_inj h1)
      rcases h2 with h2 | h2
      · rw [Fin.ext h2, hk]
      · have := (region k).1
        rw [h2.1] at this
        exact absurd this (lt_irrefl _)
  refine ⟨inj, ?_, meet⟩
  intro e v hv
  -- every vertex is an end of another edge
  have other : v ≠ ((fans m).ends e).1 → v ≠ ((fans m).ends e).2 →
      ∃ f, f ≠ e ∧ (v = ((fans m).ends f).1 ∨ v = ((fans m).ends f).2) := by
    intro h1 h2
    have own : ∃ f, v = ((fans m).ends f).1 ∨ v = ((fans m).ends f).2 := by
      rcases v with _ | _ | ⟨i, _ | s | s | s | s⟩
      exacts [⟨.OZ, .inl rfl⟩, ⟨.OZ, .inr rfl⟩, ⟨.VO i, .inl rfl⟩, ⟨.NO s i, .inl rfl⟩,
        ⟨.AZ s i, .inl rfl⟩, ⟨.CV s i, .inl rfl⟩, ⟨.LZ s i, .inl rfl⟩]
    obtain ⟨f, hf⟩ := own
    refine ⟨f, ?_, hf⟩
    rintro rfl
    exact hf.elim h1 h2
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hv'⟩ := other hcon.1 hcon.2
  have hvf : fanPos m v ∈ segment ℝ (fanPos m ((fans m).ends f).1) (fanPos m ((fans m).ends f).2) := by
    rcases hv' with h | h <;> rw [← h]
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  obtain ⟨u, h4, _, h5⟩ := meet e f hf.symm _ hv hvf
  obtain rfl : v = u := inj h5
  exact h4.elim hcon.1 hcon.2

end PlanarGap
