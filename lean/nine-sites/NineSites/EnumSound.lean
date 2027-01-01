import NineSites.Enum
import NineSites.TopoBits
import NineSites.Insert

set_option autoImplicit false

/-! # Soundness of the enumeration of rays -/
namespace NineSites.Topo
open Finset NineSites.Cone

theorem testBit_or (a b : UInt64) (i : ℕ) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  rw [UInt64.toNat_or, Nat.testBit_or]

theorem has_set (m : Mask) (v u : ℕ) (hv : v < 192) (hu : u < 192) :
    (m.set v).has u = (m.has u || decide (u = v)) := by
  have hm : ∀ x : ℕ, x % 64 < 64 := fun x => Nat.mod_lt _ (by norm_num)
  rw [has_eq, has_eq]
  simp only [Mask.set, Mask.word]
  split_ifs with h1 h2 h3 h4 h5 h6 <;>
    first
      | (rw [testBit_or, testBit_one_shift _ _ (hm u) (hm v)]
         congr 1
         rw [decide_eq_decide]
         omega)
      | (have : u ≠ v := by omega
         simp [this])
      | omega

theorem word_ext {a b : UInt64} (h : ∀ i < 64, a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  rw [← UInt64.toNat_inj]
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 64
  · exact h i hi
  · have : ∀ w : UInt64, w.toNat.testBit i = false := fun w =>
      Nat.testBit_lt_two_pow (w.toNat_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this, this]

theorem mask_ext {m n : Mask} (h : ∀ v < 192, m.has v = n.has v) : m = n := by
  have h1 : m.a = n.a := word_ext fun i hi => by
    have := h i (by omega)
    rw [has_eq, has_eq, Nat.mod_eq_of_lt hi] at this
    simpa [Mask.word, hi] using this
  have h2 : m.b = n.b := word_ext fun i hi => by
    have := h (i + 64) (by omega)
    rw [has_eq, has_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this
    simpa [Mask.word, show i + 64 < 128 by omega] using this
  have h3 : m.c = n.c := word_ext fun i hi => by
    have := h (i + 128) (by omega)
    rw [has_eq, has_eq, show (i + 128) % 64 = i by omega] at this
    simpa [Mask.word, show ¬ i + 128 < 64 by omega] using this
  cases m; cases n; simp_all

theorem ne_spec {m n : Mask} (h : (m == n) = false) : ∃ v < 192, m.has v ≠ n.has v := by
  by_contra hn
  push Not at hn
  rw [mask_ext hn] at h
  have : (n == n) = true := by
    cases n; show ((_ == _) && ((_ == _) && (_ == _))) = true; simp
  rw [this] at h
  exact absurd h (by decide)

theorem sub_has {m n : Mask} (h : m.sub n = true) (v : ℕ) (hv : m.has v = true) :
    n.has v = true := by
  simp only [Mask.sub, Bool.and_eq_true, beq_iff_eq] at h
  have e : m.inter n = m := by
    cases m; cases n; simp only [Mask.inter, Mask.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [← e, has_inter, Bool.and_eq_true] at hv
  exact hv.2

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {ws : ℕ → J}

/-- The first `r` rows. -/
def firstRows (ws : ℕ → J) (r : ℕ) : Finset J := (range r).image ws

omit [Fintype J] in
theorem firstRows_succ (ws : ℕ → J) (r : ℕ) : firstRows ws (r + 1) = insert (ws r) (firstRows ws r) := by
  rw [firstRows, range_add_one, image_insert]; rfl

omit [Fintype J] in
theorem mem_firstRows {r p : ℕ} (h : p < r) : ws p ∈ firstRows ws r :=
  mem_image_of_mem ws (mem_range.2 h)

/-- The vector `a` is described by `v`, with `r` rows inserted and `n` rows to come. -/
structure Desc (E : Submodule ℝ (J → ℝ)) (ws : ℕ → J) (r n : ℕ) (v : Ray) (a : J → ℝ) : Prop where
  mem : a ∈ E
  nonneg : ∀ p < r, 0 ≤ a (ws p)
  ne : ∃ p < r, a (ws p) ≠ 0
  zero : ∀ p < 192, v.z.has p = true ↔ p < r ∧ a (ws p) = 0
  rest : v.y.map (fun x : ℤ => (x : ℝ)) = (List.range' r n).map fun p => a (ws p)

/-- The set of vectors described by a list. -/
def All (E : Submodule ℝ (J → ℝ)) (ws : ℕ → J) (r n : ℕ) (l : List Ray) : Set (J → ℝ) :=
  {a | ∃ v ∈ l, Desc E ws r n v a}

omit [Fintype J] in
theorem Desc.cons {r n : ℕ} {v : Ray} {a : J → ℝ} (h : Desc E ws r (n + 1) v a) :
    ∃ x t, v.y = x :: t ∧ (x : ℝ) = a (ws r) ∧
      t.map (fun x : ℤ => (x : ℝ)) = (List.range' (r + 1) n).map fun p => a (ws p) := by
  have h1 := h.rest
  rw [List.range'_succ, List.map_cons] at h1
  obtain ⟨x, t, h2, h3, h4⟩ := List.map_eq_cons_iff.1 h1
  exact ⟨x, t, h2, h3, h4⟩

theorem mem_positive {l : List Ray} {h : ℤ} {b : Ray} :
    (h, b) ∈ positive l ↔ 0 < h ∧ (⟨b.z, h :: b.y⟩ : Ray) ∈ l := by
  induction l with
  | nil => simp [positive]
  | cons v l ih =>
    obtain ⟨z, y⟩ := v
    rcases y with _ | ⟨x, t⟩
    · simp [positive, ih]
    · by_cases hx : 0 < x
      · simp only [positive, hx, if_true, List.mem_cons, ih, Prod.mk.injEq, Ray.mk.injEq,
          List.cons.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
          · exact ⟨hx, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, (⟨h2, h3, h4⟩ | h2)⟩
          · exact Or.inl ⟨h3, by cases b; simp_all⟩
          · exact Or.inr ⟨h1, h2⟩
      · simp only [positive, hx, if_false, List.mem_cons, ih, Ray.mk.injEq, List.cons.injEq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, (⟨_, h3, _⟩ | h2)⟩
          · exact absurd (h3 ▸ h1) hx
          · exact ⟨h1, h2⟩

theorem mem_negative {l : List Ray} {h : ℤ} {b : Ray} :
    (h, b) ∈ negative l ↔ 0 < h ∧ (⟨b.z, -h :: b.y⟩ : Ray) ∈ l := by
  induction l with
  | nil => simp [negative]
  | cons v l ih =>
    obtain ⟨z, y⟩ := v
    rcases y with _ | ⟨x, t⟩
    · simp [negative, ih]
    · by_cases hx : x < 0
      · simp only [negative, hx, if_true, List.mem_cons, ih, Prod.mk.injEq, Ray.mk.injEq,
          List.cons.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
          · exact ⟨by omega, Or.inl ⟨rfl, by omega, rfl⟩⟩
          · exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, (⟨h2, h3, h4⟩ | h2)⟩
          · exact Or.inl ⟨by omega, by cases b; simp_all⟩
          · exact Or.inr ⟨h1, h2⟩
      · simp only [negative, hx, if_false, List.mem_cons, ih, Ray.mk.injEq, List.cons.injEq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, (⟨_, h3, _⟩ | h2)⟩
          · omega
          · exact ⟨h1, h2⟩

theorem mem_level {r : ℕ} {l : List Ray} {w : Ray} :
    w ∈ level r l ↔ ∃ z t, (⟨z, 0 :: t⟩ : Ray) ∈ l ∧ w = ⟨z.set r, t⟩ := by
  induction l with
  | nil => simp [level]
  | cons v l ih =>
    obtain ⟨z, y⟩ := v
    rcases y with _ | ⟨x, t⟩
    · simp [level, ih]
    · by_cases hx : x = 0
      · subst hx
        simp only [level, if_true, List.mem_cons, ih, Ray.mk.injEq, List.cons.injEq, true_and]
        constructor
        · rintro (rfl | ⟨z', t', h, rfl⟩)
          · exact ⟨z, t, Or.inl ⟨rfl, rfl⟩, rfl⟩
          · exact ⟨z', t', Or.inr h, rfl⟩
        · rintro ⟨z', t', (⟨rfl, rfl⟩ | h), rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨z', t', h, rfl⟩
      · simp only [level, hx, if_false, List.mem_cons, ih, Ray.mk.injEq, List.cons.injEq]
        constructor
        · rintro ⟨z', t', h, rfl⟩; exact ⟨z', t', Or.inr h, rfl⟩
        · rintro ⟨z', t', (⟨_, h, _⟩ | h), rfl⟩
          · exact absurd h.symm hx
          · exact ⟨z', t', h, rfl⟩

/-- The condition under which a pair is not combined. -/
def skipped (d : ℕ) (zs : List Mask) (a b : Mask) : Bool :=
  decide ((a.inter b).count + 2 < d) || zs.any (third (a.inter b) a b)

theorem mem_cross {d r : ℕ} {zs : List Mask} {h : ℤ} {a : Ray} {l : List (ℤ × Ray)}
    {acc : List Ray} {w : Ray} : w ∈ cross d r zs h a l acc ↔ w ∈ acc ∨
      ∃ k b, (k, b) ∈ l ∧ skipped d zs a.z b.z = false ∧
        w = ⟨(a.z.inter b.z).set r, scale (combine h k a.y b.y)⟩ := by
  induction l generalizing acc with
  | nil => simp [cross]
  | cons q l ih =>
    obtain ⟨k, b⟩ := q
    unfold cross
    by_cases h1 : (a.z.inter b.z).count + 2 < d
    · have hs : skipped d zs a.z b.z = true := by simp [skipped, h1]
      simp only [h1, if_true, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨k', b', h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k', b', Or.inr h, h'⟩
      · rintro (h | ⟨k', b', (⟨rfl, rfl⟩ | h), h', h''⟩)
        · exact Or.inl h
        · rw [hs] at h'; exact absurd h' (by decide)
        · exact Or.inr ⟨k', b', h, h', h''⟩
    · by_cases h2 : zs.any (third (a.z.inter b.z) a.z b.z) = true
      · have hs : skipped d zs a.z b.z = true := by simp [skipped, h2]
        simp only [h1, if_false, h2, if_true, ih, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (h | ⟨k', b', h, h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨k', b', Or.inr h, h'⟩
        · rintro (h | ⟨k', b', (⟨rfl, rfl⟩ | h), h', h''⟩)
          · exact Or.inl h
          · rw [hs] at h'; exact absurd h' (by decide)
          · exact Or.inr ⟨k', b', h, h', h''⟩
      · have hs : skipped d zs a.z b.z = false := by
          rw [Bool.not_eq_true] at h2
          simp [skipped, h1, h2]
        simp only [h1, if_false, h2, Bool.false_eq_true, ih, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ((h | h) | ⟨k', b', h, h'⟩)
          · exact Or.inr ⟨k, b, Or.inl ⟨rfl, rfl⟩, hs, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨k', b', Or.inr h, h'⟩
        · rintro (h | ⟨k', b', (⟨rfl, rfl⟩ | h), h', h''⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h'')
          · exact Or.inr ⟨k', b', h, h', h''⟩

theorem mem_crossAll {d r : ℕ} {zs : List Mask} {neg pos : List (ℤ × Ray)}
    {acc : List Ray} {w : Ray} : w ∈ crossAll d r zs neg pos acc ↔ w ∈ acc ∨
      ∃ h a k b, (h, a) ∈ pos ∧ (k, b) ∈ neg ∧ skipped d zs a.z b.z = false ∧
        w = ⟨(a.z.inter b.z).set r, scale (combine h k a.y b.y)⟩ := by
  induction pos generalizing acc with
  | nil => simp [crossAll]
  | cons q pos ih =>
    obtain ⟨h, a⟩ := q
    unfold crossAll
    rw [ih, mem_cross]
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((h1 | ⟨k, b, h1⟩) | ⟨h', a', k, b, h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h, a, k, b, Or.inl ⟨rfl, rfl⟩, h1⟩
      · exact Or.inr ⟨h', a', k, b, Or.inr h1, h2⟩
    · rintro (h1 | ⟨h', a', k, b, (⟨rfl, rfl⟩ | h1), h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨k, b, h2⟩)
      · exact Or.inr ⟨h', a', k, b, h1, h2⟩

/-! ### Arithmetic of the stored values -/

theorem gcdList_dvd (l : List ℤ) (g : ℕ) :
    (gcdList l g ∣ g) ∧ ∀ x ∈ l, ((gcdList l g : ℕ) : ℤ) ∣ x := by
  induction l generalizing g with
  | nil => simp [gcdList]
  | cons x l ih =>
    unfold gcdList
    by_cases h : g = 1
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨h1, h2⟩ := ih (Nat.gcd g x.natAbs)
      refine ⟨h1.trans (Nat.gcd_dvd_left _ _), fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Int.natCast_dvd.2 (h1.trans (Nat.gcd_dvd_right _ _))
      · exact h2 y hy

/-- Scaling divides all values by one positive number. -/
theorem scale_spec (l : List ℤ) : ∃ c : ℝ, 0 < c ∧
    (scale l).map (fun x : ℤ => (x : ℝ)) = l.map fun x : ℤ => c * (x : ℝ) := by
  unfold scale
  by_cases h : gcdList l 0 ≤ 1
  · refine ⟨1, one_pos, ?_⟩
    simp only [h, if_true, one_mul]
  · have hg : (0 : ℝ) < gcdList l 0 := by
      have : 0 < gcdList l 0 := by omega
      exact_mod_cast this
    refine ⟨1 / gcdList l 0, one_div_pos.2 hg, ?_⟩
    simp only [h, if_false, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨y, hy⟩ := (gcdList_dvd l 0).2 x hx
    have h1 : ((gcdList l 0 : ℕ) : ℤ) ≠ 0 := by
      intro h; rw [Int.natCast_eq_zero] at h; omega
    simp only [Function.comp]
    generalize hG : ((gcdList l 0 : ℕ) : ℤ) = G at h1 hy
    have hG' : ((gcdList l 0 : ℕ) : ℝ) = (G : ℝ) := by rw [← hG]; norm_cast
    rw [hy, Int.mul_ediv_cancel_left _ h1, hG', Int.cast_mul, ← mul_assoc, one_div_mul_cancel, one_mul]
    exact_mod_cast h1

theorem combine_spec (h k : ℤ) (f g : ℕ → ℝ) : ∀ (ps : List ℕ) (a b : List ℤ),
    a.map (fun x : ℤ => (x : ℝ)) = ps.map f → b.map (fun x : ℤ => (x : ℝ)) = ps.map g →
    (combine h k a b).map (fun x : ℤ => (x : ℝ)) = ps.map fun p => (k : ℝ) * f p + (h : ℝ) * g p
  | [], a, b, ha, hb => by
    rw [List.map_nil, List.map_eq_nil_iff] at ha
    subst ha; rfl
  | p :: ps, a, b, ha, hb => by
    rw [List.map_cons] at ha hb
    obtain ⟨x, a', rfl, h1, h2⟩ := List.map_eq_cons_iff.1 ha
    obtain ⟨y, b', rfl, h3, h4⟩ := List.map_eq_cons_iff.1 hb
    simp only [combine, List.map_cons, combine_spec h k f g ps a' b' h2 h4, ← h1, ← h3]
    push_cast; rfl

/-! ### One step -/

omit [Fintype J] in
theorem mem_zset_first {r : ℕ} {a : J → ℝ} {p : ℕ} (h : p < r) :
    ws p ∈ zset (firstRows ws r) a ↔ a (ws p) = 0 := by
  rw [mem_zset]; exact ⟨And.right, fun h' => ⟨mem_firstRows h, h'⟩⟩

omit [Fintype J] in
/-- A set of rows given by positions. -/
theorem firstRows_forall {r : ℕ} {P : J → Prop} :
    (∀ j ∈ firstRows ws r, P j) ↔ ∀ p < r, P (ws p) := by
  simp [firstRows]

structure Good (E : Submodule ℝ (J → ℝ)) (ws : ℕ → J) (r n : ℕ) (l : List Ray) : Prop where
  real : ∀ v ∈ l, ∃ a, Desc E ws r n v a
  covers : Covers E (firstRows ws r) (All E ws r n l)

theorem skip_of_skipped {r n d : ℕ} {l : List Ray} (hG : Good E ws r n l) (hr : r ≤ 192)
    (hd : dim E (firstRows ws r) = d) {va vb : Ray} {a b : J → ℝ} (ha : Desc E ws r n va a)
    (hb : Desc E ws r n vb b) (h : skipped d (l.map (·.z)) va.z vb.z = true) :
    Skip E (firstRows ws r) (All E ws r n l) a b := by
  have hcom : ∀ p < 192, (va.z.inter vb.z).has p = true ↔
      p < r ∧ ws p ∈ zset (firstRows ws r) a ∩ zset (firstRows ws r) b := by
    intro p hp
    rw [has_inter, Bool.and_eq_true, ha.zero p hp, hb.zero p hp]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      exact ⟨h1, mem_inter.2 ⟨(mem_zset_first h1).2 h2, (mem_zset_first h1).2 h3⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := mem_inter.1 h2
      exact ⟨⟨h1, (mem_zset_first h1).1 h3⟩, h1, (mem_zset_first h1).1 h4⟩
  rw [skipped, Bool.or_eq_true, decide_eq_true_iff] at h
  rcases h with h | h
  · left
    rw [hd]
    refine lt_of_le_of_lt (Nat.add_le_add_right ?_ 2) h
    rw [count_eq]
    refine (card_le_card (s := zset (firstRows ws r) a ∩ zset (firstRows ws r) b)
      (t := (va.z.inter vb.z).toSet.image fun p => ws p.val) fun j hj => ?_).trans card_image_le
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (zset_subset _ _ (mem_inter.1 hj).1)
    have hp := mem_range.1 hp
    exact mem_image.2 ⟨⟨p, by omega⟩, mem_toSet.2 ((hcom p (by omega)).2 ⟨hp, hj⟩), rfl⟩
  · right
    obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
    obtain ⟨vc, hvc, rfl⟩ := List.mem_map.1 hz
    obtain ⟨c, hc⟩ := hG.real vc hvc
    simp only [third, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hsub : ∀ p < 192, (va.z.inter vb.z).has p = true → vc.z.has p = true :=
      fun p _ h => sub_has h1 p h
    have hne : ∀ {v : Ray} {x : J → ℝ}, Desc E ws r n v x → (vc.z == v.z) = false →
        zset (firstRows ws r) c ≠ zset (firstRows ws r) x := by
      intro v x hx hvx e
      obtain ⟨p, hp, h⟩ := ne_spec hvx
      refine h (Bool.eq_iff_iff.2 ?_)
      rw [hc.zero p hp, hx.zero p hp]
      refine and_congr_right fun hpr => ?_
      rw [← mem_zset_first (ws := ws) hpr, ← mem_zset_first (ws := ws) hpr, e]
    refine ⟨c, ⟨vc, hvc, hc⟩, ?_, ?_, hne ha h3, hne hb h4⟩
    · obtain ⟨p, hp, h⟩ := hc.ne
      exact ⟨ws p, mem_firstRows hp, h⟩
    · refine (ssubset_iff_of_subset fun j hj => ?_).2 ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 (zset_subset _ _ (mem_inter.1 hj).1)
        have hp := mem_range.1 hp
        exact (mem_zset_first hp).2
          ((hc.zero p (by omega)).1 (hsub p (by omega) ((hcom p (by omega)).2 ⟨hp, hj⟩))).2
      · obtain ⟨p, hp, h⟩ := ne_spec h2
        have h5 : vc.z.has p = true := by
          by_contra h6
          refine h ?_
          rw [Bool.not_eq_true] at h6
          rw [h6]
          symm
          by_contra h7
          rw [Bool.not_eq_false] at h7
          rw [hsub p hp h7] at h6
          exact absurd h6 (by decide)
        obtain ⟨h6, h7⟩ := (hc.zero p hp).1 h5
        refine ⟨ws p, (mem_zset_first h6).2 h7, fun h8 => h ?_⟩
        rw [h5, (hcom p hp).2 ⟨h6, h8⟩]

theorem good_step {r n d : ℕ} {l : List Ray} (hG : Good E ws r (n + 1) l) (hr : r < 192)
    (hd : dim E (firstRows ws r) = d)
    (hdet : ∀ y ∈ E, (∀ j ∈ firstRows ws r, y j = 0) → y (ws r) = 0) :
    Good E ws (r + 1) n (step d r l) := by
  -- the three kinds of new entries
  have keep : ∀ {v : Ray} {a : J → ℝ} {x : ℤ} {t : List ℤ}, Desc E ws r (n + 1) v a → v.y = x :: t →
      0 < x → Desc E ws (r + 1) n ⟨v.z, t⟩ a := by
    intro v a x t h e hx
    obtain ⟨x', t', e', h1, h2⟩ := h.cons
    rw [e, List.cons.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    have hx' : 0 < a (ws r) := by rw [← h1]; exact_mod_cast hx
    refine ⟨h.mem, fun p hp => ?_, ?_, fun p hp => ?_, h2⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact h.nonneg p hp
      · exact hx'.le
    · exact ⟨r, r.lt_succ_self, hx'.ne'⟩
    · rw [h.zero p hp]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨by omega, h4⟩
      · rintro ⟨h3, h4⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h3 | rfl
        · exact ⟨h3, h4⟩
        · exact absurd h4 hx'.ne'
  have flat : ∀ {v : Ray} {a : J → ℝ} {t : List ℤ}, Desc E ws r (n + 1) v a → v.y = 0 :: t →
      Desc E ws (r + 1) n ⟨v.z.set r, t⟩ a := by
    intro v a t h e
    obtain ⟨x', t', e', h1, h2⟩ := h.cons
    rw [e, List.cons.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    have hx' : a (ws r) = 0 := by rw [← h1]; norm_num
    refine ⟨h.mem, fun p hp => ?_, ?_, fun p hp => ?_, h2⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact h.nonneg p hp
      · exact hx'.ge
    · obtain ⟨p, hp, hne⟩ := h.ne; exact ⟨p, by omega, hne⟩
    · rw [has_set _ _ _ hr hp, Bool.or_eq_true, h.zero p hp, decide_eq_true_iff]
      constructor
      · rintro (⟨h3, h4⟩ | rfl)
        · exact ⟨by omega, h4⟩
        · exact ⟨by omega, hx'⟩
      · rintro ⟨h3, h4⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h3 | rfl
        · exact Or.inl ⟨h3, h4⟩
        · exact Or.inr rfl
  have mix : ∀ {va vb : Ray} {a b : J → ℝ} {h k : ℤ} {ta tb : List ℤ}, Desc E ws r (n + 1) va a →
      Desc E ws r (n + 1) vb b → va.y = h :: ta → vb.y = -k :: tb → 0 < h → 0 < k →
      ∃ c : ℝ, 0 < c ∧ Desc E ws (r + 1) n
        ⟨(va.z.inter vb.z).set r, scale (combine h k ta tb)⟩
        (c • (-b (ws r) • a + a (ws r) • b)) := by
    intro va vb a b h k ta tb ha hb ea eb hh hk
    obtain ⟨x, t, e, h1, h2⟩ := ha.cons
    rw [ea, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨x, t, e, h3, h4⟩ := hb.cons
    rw [eb, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have h5 : -b (ws r) = (k : ℝ) := by rw [← h3]; push_cast; ring
    have h6 : a (ws r) = (h : ℝ) := h1.symm
    have h7 : (0 : ℝ) < h := by exact_mod_cast hh
    have h8 : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨c, hc, hsc⟩ := scale_spec (combine h k ta tb)
    have hv : ∀ j, (c • (-b (ws r) • a + a (ws r) • b)) j = c * (k * a j + h * b j) := by
      intro j; rw [h5, h6]; rfl
    have hb' : b (ws r) = -(k : ℝ) := by linarith
    have hat : (c • (-b (ws r) • a + a (ws r) • b)) (ws r) = 0 := by rw [hv, h6, hb']; ring
    have hzero : ∀ p < r, (c • (-b (ws r) • a + a (ws r) • b)) (ws p) = 0 ↔
        a (ws p) = 0 ∧ b (ws p) = 0 := by
      intro p hp
      have h9 := mul_nonneg h8.le (ha.nonneg p hp)
      have h10 := mul_nonneg h7.le (hb.nonneg p hp)
      rw [hv]
      constructor
      · intro h0
        have h11 := (mul_eq_zero.1 h0).resolve_left hc.ne'
        exact ⟨(mul_eq_zero.1 (by linarith : (k : ℝ) * a (ws p) = 0)).resolve_left h8.ne',
          (mul_eq_zero.1 (by linarith : (h : ℝ) * b (ws p) = 0)).resolve_left h7.ne'⟩
      · rintro ⟨h11, h12⟩; rw [h11, h12]; ring
    refine ⟨c, hc, E.smul_mem _ (E.add_mem (E.smul_mem _ ha.mem) (E.smul_mem _ hb.mem)),
      fun p hp => ?_, ?_, fun p hp => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · rw [hv]
        exact mul_nonneg hc.le (add_nonneg (mul_nonneg h8.le (ha.nonneg p hp))
          (mul_nonneg h7.le (hb.nonneg p hp)))
      · exact hat.ge
    · -- otherwise `a` and `b` vanish on the inserted rows
      by_contra hn
      push Not at hn
      have : ∀ j ∈ firstRows ws r, a j = 0 := firstRows_forall.2 fun p hp =>
        ((hzero p hp).1 (hn p (by omega))).1
      have := hdet a ha.mem this
      rw [h6] at this
      exact h7.ne' this
    · rw [has_set _ _ _ hr hp, Bool.or_eq_true, has_inter, Bool.and_eq_true, ha.zero p hp,
        hb.zero p hp, decide_eq_true_iff]
      constructor
      · rintro (⟨⟨h9, h10⟩, _, h11⟩ | rfl)
        · exact ⟨by omega, (hzero p h9).2 ⟨h10, h11⟩⟩
        · exact ⟨by omega, hat⟩
      · rintro ⟨h9, h10⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h9 with h9 | rfl
        · obtain ⟨h11, h12⟩ := (hzero p h9).1 h10
          exact Or.inl ⟨⟨h9, h11⟩, h9, h12⟩
        · exact Or.inr rfl
    · rw [hsc]
      have h9 := combine_spec h k _ _ _ ta tb h2 h4
      have h10 : (combine h k ta tb).map (fun x : ℤ => c * (x : ℝ)) =
          ((combine h k ta tb).map fun x : ℤ => (x : ℝ)).map fun y => c * y := by
        rw [List.map_map]; rfl
      rw [h10, h9, List.map_map]
      exact List.map_congr_left fun p _ => (hv (ws p)).symm
  have hmem : ∀ w, w ∈ step d r l ↔ (∃ z t, (⟨z, 0 :: t⟩ : Ray) ∈ l ∧ w = ⟨z.set r, t⟩) ∨
      (∃ h, (h, w) ∈ positive l) ∨
      ∃ h a k b, (h, a) ∈ positive l ∧ (k, b) ∈ negative l ∧
        skipped d (l.map (·.z)) a.z b.z = false ∧
        w = ⟨(a.z.inter b.z).set r, scale (combine h k a.y b.y)⟩ := by
    intro w
    unfold step
    rw [mem_crossAll, List.mem_append, mem_level, List.mem_map, or_assoc]
    refine or_congr_right (or_congr_left ⟨?_, ?_⟩)
    · rintro ⟨⟨h, a⟩, h1, rfl⟩; exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact ⟨_, h1, rfl⟩
  have hreal : ∀ w ∈ step d r l, ∃ a, Desc E ws (r + 1) n w a := by
    intro w hw
    rcases (hmem w).1 hw with ⟨z, t, h, rfl⟩ | ⟨h, h1⟩ | ⟨h, a, k, b, h1, h2, -, rfl⟩
    · obtain ⟨a, ha⟩ := hG.real _ h; exact ⟨a, flat (v := ⟨z, 0 :: t⟩) ha rfl⟩
    · obtain ⟨h2, h3⟩ := mem_positive.1 h1
      obtain ⟨a, ha⟩ := hG.real _ h3; exact ⟨a, keep (v := ⟨w.z, h :: w.y⟩) ha rfl h2⟩
    · obtain ⟨h3, h4⟩ := mem_positive.1 h1
      obtain ⟨h5, h6⟩ := mem_negative.1 h2
      obtain ⟨x, hx⟩ := hG.real _ h4
      obtain ⟨y, hy⟩ := hG.real _ h6
      obtain ⟨c, _, hc⟩ := mix hx hy rfl rfl h3 h5
      exact ⟨_, hc⟩
  refine ⟨hreal, ?_⟩
  rw [firstRows_succ]
  refine covers_insert hG.covers hdet ?_ ?_ ?_ ?_
  · rintro a ⟨v, _, h⟩; exact h.mem
  · rintro a ⟨v, _, h⟩
    rw [← firstRows_succ]
    exact firstRows_forall.2 h.nonneg
  · rintro a ⟨v, hv, h⟩ h0
    obtain ⟨x, t, e, h1, _⟩ := h.cons
    have hx : 0 ≤ x := by rw [← h1] at h0; exact_mod_cast h0
    rcases hx.eq_or_lt with rfl | hx
    · exact ⟨_, (hmem _).2 (Or.inl ⟨v.z, t, by rw [← e]; exact hv, rfl⟩), flat h e⟩
    · exact ⟨_, (hmem _).2 (Or.inr (Or.inl ⟨x, mem_positive.2 ⟨hx, by
        show (⟨v.z, x :: t⟩ : Ray) ∈ l
        rw [← e]; exact hv⟩⟩)), keep h e hx⟩
  · rintro a ⟨va, hva, ha⟩ b ⟨vb, hvb, hb⟩ har hbr
    obtain ⟨x, t, e, h1, _⟩ := ha.cons
    obtain ⟨y, s, e', h2, _⟩ := hb.cons
    have hx : 0 < x := by rw [← h1] at har; exact_mod_cast har
    have hy : 0 < -y := by
      rw [← h2] at hbr
      have : y < 0 := by exact_mod_cast hbr
      omega
    by_cases hs : skipped d (l.map (·.z)) va.z vb.z = true
    · exact Or.inl (skip_of_skipped hG hr.le hd ha hb hs)
    · rw [Bool.not_eq_true] at hs
      obtain ⟨c, hc, hD⟩ := mix ha hb e (by rw [neg_neg]; exact e') hx hy
      refine Or.inr ⟨_, ⟨_, (hmem _).2 (Or.inr (Or.inr ⟨x, ⟨va.z, t⟩, -y, ⟨vb.z, s⟩,
        mem_positive.2 ⟨hx, ?_⟩, mem_negative.2 ⟨hy, ?_⟩, hs, rfl⟩)), hD⟩, c, hc, fun j _ => rfl⟩
      · show (⟨va.z, x :: t⟩ : Ray) ∈ l
        rw [← e]; exact hva
      · show (⟨vb.z, - -y :: s⟩ : Ray) ∈ l
        rw [neg_neg, ← e']; exact hvb

/-- **The program finds all rays.** -/
theorem good_insertAll {d : ℕ} : ∀ (n r : ℕ) (l : List Ray), Good E ws r n l → r + n ≤ 192 →
    (∀ q, r ≤ q → q ≤ r + n → dim E (firstRows ws q) = d) →
    (∀ q, r ≤ q → q < r + n → ∀ y ∈ E, (∀ j ∈ firstRows ws r, y j = 0) → y (ws q) = 0) →
    Good E ws (r + n) 0 (insertAll d n r l)
  | 0, r, l, hG, _, _, _ => hG
  | n + 1, r, l, hG, hr, hd, hdet => by
    unfold insertAll
    have h1 := good_step (d := d) hG (by omega) (hd r le_rfl (by omega))
      (hdet r le_rfl (by omega))
    have h2 := good_insertAll n (r + 1) _ h1 (by omega) (fun q h3 h4 => hd q (by omega) (by omega))
      fun q h3 h4 y hy h5 => hdet q (by omega) (by omega) y hy fun j hj =>
        h5 j (by rw [firstRows_succ]; exact mem_insert_of_mem hj)
    rwa [show r + (n + 1) = r + 1 + n by omega]

end NineSites.Topo
