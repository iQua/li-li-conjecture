import NineSites.InsertionSound
import NineSites.CoordSound

set_option autoImplicit false

/-! # Soundness of the flexible insertion program: steps and result -/
namespace NineSites.Topo
open Finset Module NineSites.Cone

variable {J : Type} [Fintype J] [DecidableEq J]
variable {E : Submodule ℝ (J → ℝ)} {rows : Array Row} {ws : ℕ → J} {M : Model E rows ws}

omit [Fintype J] [DecidableEq J] in
theorem Is.last {D : Finset ℕ} {ls : Array ℕ} {v : R} {n : ℕ} (h : Is M D ls v)
    (hn : ls.size = n + 1) : ((lastOf v.y : ℤ) : ℝ) = M.val v.y (ws (ls.getD n 0)) := by
  have := h.size
  unfold lastOf
  rw [show v.y.size - 1 = 37 + n by omega]
  exact h.rest n (by omega)

theorem getD_pop {α : Type} (a : Array α) (d : α) {i : ℕ} (h : i + 1 < a.size) :
    a.pop.getD i d = a.getD i d := by
  rw [getD_lt _ _ (by simp; omega), getD_lt _ _ (by omega)]; simp

omit [Fintype J] [DecidableEq J] in
theorem val_pop {D : Finset ℕ} {ls : Array ℕ} {v : R} {n : ℕ} (h : Is M D ls v)
    (hn : ls.size = n + 1) : M.val v.y.pop = M.val v.y :=
  M.congr fun i hi => getD_pop _ _ (by have := h.size; omega)

omit [Fintype J] [DecidableEq J] in
theorem rest_pop {D : Finset ℕ} {ls : Array ℕ} {v : R} {n : ℕ} (h : Is M D ls v)
    (hn : ls.size = n + 1) : v.y.pop.size = 37 + ls.pop.size ∧ ∀ i < ls.pop.size,
      ((v.y.pop.getD (37 + i) 0 : ℤ) : ℝ) = M.val v.y (ws (ls.pop.getD i 0)) := by
  have hs := h.size
  have h1 : ls.pop.size = n := by simp [hn]
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [getD_pop _ _ (by omega), getD_pop _ _ (by omega)]
  exact h.rest i (by omega)

omit [Fintype J] [DecidableEq J] in
theorem Is.keep {D : Finset ℕ} {ls : Array ℕ} {v : R} {n : ℕ} (h : Is M D ls v)
    (hn : ls.size = n + 1) (hx : 0 < lastOf v.y) :
    Is M (insert (ls.getD n 0) D) ls.pop ⟨v.z, v.y.pop⟩ := by
  have hx' : 0 < M.val v.y (ws (ls.getD n 0)) := by rw [← h.last hn]; exact_mod_cast hx
  obtain ⟨h1, h2⟩ := rest_pop h hn
  have hv := val_pop h hn
  constructor
  · exact h1
  · intro i hi
    show _ = M.val v.y.pop _
    rw [hv]; exact h2 i hi
  · intro p hp
    show 0 ≤ M.val v.y.pop _
    rw [hv]
    rcases mem_insert.1 hp with rfl | hp
    · exact hx'.le
    · exact h.nonneg p hp
  · refine ⟨_, mem_insert_self _ _, ?_⟩
    show M.val v.y.pop _ ≠ 0
    rw [hv]; exact hx'.ne'
  · intro p hp
    show _ ↔ _ ∧ M.val v.y.pop _ = 0
    rw [hv, h.zero p hp]
    constructor
    · exact fun ⟨a, b⟩ => ⟨mem_insert_of_mem a, b⟩
    · rintro ⟨a, b⟩
      rcases mem_insert.1 a with rfl | a
      · exact absurd b hx'.ne'
      · exact ⟨a, b⟩

omit [Fintype J] [DecidableEq J] in
theorem Is.flat {D : Finset ℕ} {ls : Array ℕ} {v : R} {n : ℕ} (h : Is M D ls v)
    (hn : ls.size = n + 1) (hr : ls.getD n 0 < 192) (hx : lastOf v.y = 0) :
    Is M (insert (ls.getD n 0) D) ls.pop ⟨v.z.set (ls.getD n 0), v.y.pop⟩ := by
  have hx' : M.val v.y (ws (ls.getD n 0)) = 0 := by rw [← h.last hn, hx]; norm_num
  obtain ⟨h1, h2⟩ := rest_pop h hn
  have hv := val_pop h hn
  constructor
  · exact h1
  · intro i hi
    show _ = M.val v.y.pop _
    rw [hv]; exact h2 i hi
  · intro p hp
    show 0 ≤ M.val v.y.pop _
    rw [hv]
    rcases mem_insert.1 hp with rfl | hp
    · exact hx'.ge
    · exact h.nonneg p hp
  · obtain ⟨p, hp, hne⟩ := h.ne
    refine ⟨p, mem_insert_of_mem hp, ?_⟩
    show M.val v.y.pop _ ≠ 0
    rw [hv]; exact hne
  · intro p hp
    show (v.z.set _).has p = true ↔ _ ∧ M.val v.y.pop _ = 0
    rw [hv, has_set _ _ _ hr hp, Bool.or_eq_true, h.zero p hp, decide_eq_true_iff]
    constructor
    · rintro (⟨a, b⟩ | rfl)
      · exact ⟨mem_insert_of_mem a, b⟩
      · exact ⟨mem_insert_self _ _, hx'⟩
    · rintro ⟨a, b⟩
      rcases mem_insert.1 a with rfl | a
      · exact Or.inr rfl
      · exact Or.inl ⟨a, b⟩

omit [Fintype J] in
theorem Is.mix {D : Finset ℕ} {ls : Array ℕ} {va vb : R} {n : ℕ} (ha : Is M D ls va)
    (hb : Is M D ls vb) (hn : ls.size = n + 1) (hr : ls.getD n 0 < 192) (hpa : 0 < lastOf va.y)
    (hpb : lastOf vb.y < 0)
    (hdet : ∀ y ∈ E, (∀ j ∈ rowSet ws D, y j = 0) → y (ws (ls.getD n 0)) = 0) :
    let w := mixed (ls.getD n 0) (lastOf va.y) (-lastOf vb.y) ⟨va.z, va.y.pop⟩ ⟨vb.z, vb.y.pop⟩
    Is M (insert (ls.getD n 0) D) ls.pop w ∧ ∃ c : ℝ, 0 < c ∧ ∀ j, M.val w.y j =
      c * (-M.val vb.y (ws (ls.getD n 0)) * M.val va.y j +
        M.val va.y (ws (ls.getD n 0)) * M.val vb.y j) := by
  intro w
  set r := ls.getD n 0 with hrdef
  set a := M.val va.y with hadef
  set b := M.val vb.y with hbdef
  have la : ((lastOf va.y : ℤ) : ℝ) = a (ws r) := ha.last hn
  have lb : ((lastOf vb.y : ℤ) : ℝ) = b (ws r) := hb.last hn
  have h7 : 0 < a (ws r) := by rw [← la]; exact_mod_cast hpa
  have h8 : 0 < -b (ws r) := by rw [← lb]; exact_mod_cast (by omega : 0 < -lastOf vb.y)
  obtain ⟨sa, ra⟩ := rest_pop ha hn
  obtain ⟨sb, rb⟩ := rest_pop hb hn
  obtain ⟨hsz, c, hc, hent⟩ := join_spec (lastOf va.y) (-lastOf vb.y) va.y.pop vb.y.pop
    (by rw [sa, sb])
  have hval : ∀ j, M.val w.y j = c * (-b (ws r) * a j + a (ws r) * b j) := by
    intro j
    have := M.lin va.y.pop vb.y.pop w.y 1 (c * a (ws r)) (c * -b (ws r)) (fun i _ => by
      rw [show w.y = join _ _ _ _ from rfl, hent i, ← la, ← lb]; push_cast; ring) j
    rw [val_pop ha hn, val_pop hb hn] at this
    linear_combination this
  have hat : M.val w.y (ws r) = 0 := by rw [hval]; ring
  have hzero : ∀ p ∈ D, M.val w.y (ws p) = 0 ↔ a (ws p) = 0 ∧ b (ws p) = 0 := by
    intro p hp
    have h9 := mul_nonneg h8.le (ha.nonneg p hp)
    have h10 := mul_nonneg h7.le (hb.nonneg p hp)
    rw [hval]
    constructor
    · intro h0
      have h11 := (mul_eq_zero.1 h0).resolve_left hc.ne'
      exact ⟨(mul_eq_zero.1 (by linarith : -b (ws r) * a (ws p) = 0)).resolve_left h8.ne',
        (mul_eq_zero.1 (by linarith : a (ws r) * b (ws p) = 0)).resolve_left h7.ne'⟩
    · rintro ⟨h11, h12⟩; rw [h11, h12]; ring
  refine ⟨⟨?_, fun i hi => ?_, fun p hp => ?_, ?_, fun p hp => ?_⟩, c, hc, hval⟩
  · show (join _ _ _ _).size = _
    rw [hsz, sa]
  · show ((join _ _ _ _).getD (37 + i) 0 : ℝ) = _
    rw [hent, ra i hi, rb i hi, hval, ← la, ← lb]; push_cast; ring
  · rcases mem_insert.1 hp with rfl | hp
    · exact hat.ge
    · rw [hval]
      exact mul_nonneg hc.le (add_nonneg (mul_nonneg h8.le (ha.nonneg p hp))
        (mul_nonneg h7.le (hb.nonneg p hp)))
  · by_contra hne
    push Not at hne
    have : ∀ j ∈ rowSet ws D, a j = 0 := rowSet_forall.2 fun p hp =>
      ((hzero p hp).1 (hne p (mem_insert_of_mem hp))).1
    exact h7.ne' (hdet a (M.mem _) this)
  · show ((va.z.inter vb.z).set r).has p = true ↔ _
    rw [has_set _ _ _ hr hp, Bool.or_eq_true, has_inter, Bool.and_eq_true, ha.zero p hp,
      hb.zero p hp, decide_eq_true_iff]
    constructor
    · rintro (⟨⟨h9, h10⟩, _, h11⟩ | rfl)
      · exact ⟨mem_insert_of_mem h9, (hzero p h9).2 ⟨h10, h11⟩⟩
      · exact ⟨mem_insert_self _ _, hat⟩
    · rintro ⟨h9, h10⟩
      rcases mem_insert.1 h9 with rfl | h9
      · exact Or.inr rfl
      · obtain ⟨h11, h12⟩ := (hzero p h9).1 h10
        exact Or.inl ⟨⟨h9, h11⟩, h9, h12⟩

theorem skip_of_dropped {D : Finset ℕ} {ls : Array ℕ} {l : List R} {d : ℕ}
    (hG : ∀ v ∈ l, Is M D ls v) (hD : ∀ p ∈ D, p < 192) (hd : dim E (rowSet ws D) = d) {va vb : R}
    (ha : Is M D ls va) (hb : Is M D ls vb) (h : Dropped d (l.map (·.z)) va.z vb.z) :
    Skip E (rowSet ws D) (vals M l) (M.val va.y) (M.val vb.y) := by
  set a := M.val va.y with hadef
  set b := M.val vb.y with hbdef
  have hcom : ∀ p < 192, (va.z.inter vb.z).has p = true ↔
      p ∈ D ∧ ws p ∈ zset (rowSet ws D) a ∩ zset (rowSet ws D) b := by
    intro p hp
    rw [has_inter, Bool.and_eq_true, ha.zero p hp, hb.zero p hp]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      exact ⟨h1, mem_inter.2 ⟨(mem_zset_rowSet h1).2 h2, (mem_zset_rowSet h1).2 h3⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := mem_inter.1 h2
      exact ⟨⟨h1, (mem_zset_rowSet h1).1 h3⟩, h1, (mem_zset_rowSet h1).1 h4⟩
  rcases h with h | ⟨z, hz, h⟩
  · left
    rw [hd]
    refine lt_of_le_of_lt (Nat.add_le_add_right ?_ 2) h
    rw [count_eq]
    refine (card_le_card (s := zset (rowSet ws D) a ∩ zset (rowSet ws D) b)
      (t := (va.z.inter vb.z).toSet.image fun p => ws p.val) fun j hj => ?_).trans card_image_le
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (zset_subset _ _ (mem_inter.1 hj).1)
    exact mem_image.2 ⟨⟨p, hD p hp⟩, mem_toSet.2 ((hcom p (hD p hp)).2 ⟨hp, hj⟩), rfl⟩
  · right
    obtain ⟨vc, hvc, rfl⟩ := List.mem_map.1 hz
    have hc := hG vc hvc
    set c := M.val vc.y with hcdef
    simp only [third, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hsub : ∀ p < 192, (va.z.inter vb.z).has p = true → vc.z.has p = true :=
      fun p _ h => sub_has h1 p h
    have hne : ∀ {v : R}, Is M D ls v → (vc.z == v.z) = false →
        zset (rowSet ws D) c ≠ zset (rowSet ws D) (M.val v.y) := by
      intro v hx hvx e
      obtain ⟨p, hp, h⟩ := ne_spec hvx
      refine h (Bool.eq_iff_iff.2 ?_)
      rw [hc.zero p hp, hx.zero p hp]
      refine and_congr_right fun hpr => ?_
      rw [← mem_zset_rowSet (ws := ws) hpr, ← mem_zset_rowSet (ws := ws) hpr, e]
    refine ⟨c, ⟨vc, hvc, rfl⟩, ?_, ?_, hne ha h3, hne hb h4⟩
    · obtain ⟨p, hp, h⟩ := hc.ne
      exact ⟨ws p, mem_image_of_mem ws hp, h⟩
    · refine (ssubset_iff_of_subset fun j hj => ?_).2 ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 (zset_subset _ _ (mem_inter.1 hj).1)
        exact (mem_zset_rowSet hp).2
          ((hc.zero p (hD p hp)).1 (hsub p (hD p hp) ((hcom p (hD p hp)).2 ⟨hp, hj⟩))).2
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
        refine ⟨ws p, (mem_zset_rowSet h6).2 h7, fun h8 => h ?_⟩
        rw [h5, (hcom p hp).2 ⟨h6, h8⟩]

omit [Fintype J] in
theorem rowSet_insert (r : ℕ) (D : Finset ℕ) :
    rowSet ws (insert r D) = insert (ws r) (rowSet ws D) := image_insert ws r D

theorem Fine.step {D : Finset ℕ} {ls : Array ℕ} {l : List R} {n d : ℕ} (h : Fine M D ls l)
    (hn : ls.size = n + 1) (hr : ls.getD n 0 < 192) (hD : ∀ p ∈ D, p < 192)
    (hd : dim E (rowSet ws D) = d)
    (hdet : ∀ y ∈ E, (∀ j ∈ rowSet ws D, y j = 0) → y (ws (ls.getD n 0)) = 0) (w0 : Bool) :
    Fine M (insert (ls.getD n 0) D) ls.pop
      (meetRays d (ls.getD n 0) w0 (l.map (·.z)) (split (ls.getD n 0) l ⟨[], [], []⟩).neg
        (split (ls.getD n 0) l ⟨[], [], []⟩).pos (split (ls.getD n 0) l ⟨[], [], []⟩).zero) := by
  set r := ls.getD n 0 with hrdef
  obtain ⟨sp, sq, so⟩ := split_spec r l ⟨[], [], []⟩
  set s := split r l ⟨[], [], []⟩ with hs
  simp only [List.not_mem_nil, false_or] at sp sq so
  obtain ⟨m1, m2, m3⟩ := meetRays_spec d r w0 (l.map (·.z)) s.neg s.pos s.zero
  have hreal : ∀ w ∈ meetRays d r w0 (l.map (·.z)) s.neg s.pos s.zero,
      Is M (insert r D) ls.pop w := by
    intro w hw
    rcases m3 w hw with hw | ⟨x, hw⟩ | ⟨x, a, k, b, h1, h2, rfl⟩
    · obtain ⟨v, hv, h0, rfl⟩ := (so w).1 hw
      exact (h.real v hv).flat hn hr h0
    · obtain ⟨v, hv, h0, _, rfl⟩ := (sp x w).1 hw
      exact (h.real v hv).keep hn h0
    · obtain ⟨va, hva, h3, rfl, rfl⟩ := (sp x a).1 h1
      obtain ⟨vb, hvb, h4, rfl, rfl⟩ := (sq k b).1 h2
      exact ((h.real va hva).mix (h.real vb hvb) hn hr h3 h4 hdet).1
  refine ⟨hreal, ?_⟩
  rw [rowSet_insert]
  refine covers_insert h.covers hdet ?_ ?_ ?_ ?_
  · rintro a ⟨v, _, rfl⟩; exact M.mem _
  · rintro a ⟨v, hv, rfl⟩
    rw [← rowSet_insert]
    exact rowSet_forall.2 (hreal v hv).nonneg
  · rintro a ⟨v, hv, rfl⟩ h0
    have h1 := (h.real v hv).last hn
    rw [← hrdef] at h1
    rw [← h1] at h0
    have h0 : 0 ≤ lastOf v.y := by exact_mod_cast h0
    have e : M.val v.y = M.val v.y.pop := (val_pop (h.real v hv) hn).symm
    rcases h0.eq_or_lt with h2 | h2
    · exact ⟨⟨v.z.set r, v.y.pop⟩, m1 _ ((so _).2 ⟨v, hv, h2.symm, rfl⟩), e⟩
    · exact ⟨⟨v.z, v.y.pop⟩, (m2 _ _ ((sp _ _).2 ⟨v, hv, h2, rfl, rfl⟩)).1, e⟩
  · rintro a ⟨va, hva, rfl⟩ b ⟨vb, hvb, rfl⟩ h1 h2
    have h3 := (h.real va hva).last hn
    have h4 := (h.real vb hvb).last hn
    rw [← hrdef] at h3 h4
    rw [← h3] at h1
    rw [← h4] at h2
    have h1 : 0 < lastOf va.y := by exact_mod_cast h1
    have h2 : lastOf vb.y < 0 := by exact_mod_cast h2
    rcases (m2 _ _ ((sp _ _).2 ⟨va, hva, h1, rfl, rfl⟩)).2 _ _
      ((sq _ _).2 ⟨vb, hvb, h2, rfl, rfl⟩) with hs | hs
    · exact Or.inl (skip_of_dropped h.real hD hd (h.real va hva) (h.real vb hvb) hs)
    · obtain ⟨_, c, hc, hv⟩ := (h.real va hva).mix (h.real vb hvb) hn hr h1 h2 hdet
      exact Or.inr ⟨_, ⟨_, hs, rfl⟩, c, hc, fun j _ => hv j⟩

/-! ### All steps -/

theorem insertRows_fine {d : ℕ} {U : Finset ℕ} (hU : ∀ p ∈ U, p < 192) :
    ∀ (n : ℕ) (ls : Array ℕ) (l : List R) (lim : ℕ) (D : Finset ℕ) (l' : List R), ls.size = n →
      (∀ p, p ∈ U ↔ p ∈ D ∨ ∃ i < ls.size, ls.getD i 0 = p) → Fine M D ls l →
      (∀ D', D ⊆ D' → D' ⊆ U → dim E (rowSet ws D') = d) →
      (∀ y ∈ E, (∀ j ∈ rowSet ws D, y j = 0) → ∀ p ∈ U, y (ws p) = 0) →
      insertRows d n ls l lim = some l' → Fine M U #[] l' := by
  intro n
  induction n with
  | zero =>
    intro ls l lim D l' hn hUD hF _ _ h
    simp only [insertRows, Option.some.injEq] at h
    subst h
    have e : ls = #[] := Array.eq_empty_of_size_eq_zero hn
    subst e
    have : U = D := by ext p; rw [hUD]; simp
    rw [this]; exact hF
  | succ n ih =>
    intro ls l lim D l' hn hUD hF hdim hdet h
    unfold insertRows at h
    generalize hck : (if n = 0 then (0, 0) else choose l (n + 1) (lim + 1) n) = ck at h
    obtain ⟨cost, k⟩ := ck
    simp only at h
    by_cases hlim : lim < cost
    · rw [ite_eq_left hlim] at h; exact absurd h (by simp)
    rw [ite_eq_right hlim] at h
    -- the moved column
    have hmove : Fine M D (ls.swapIfInBounds k n)
        (if k = n then l else l.map fun v => ⟨v.z, v.y.swapIfInBounds (37 + k) (37 + n)⟩) := by
      by_cases hk : k = n
      · rw [ite_eq_left hk, hk]
        have : ls.swapIfInBounds n n = ls := by
          apply Array.ext
          · simp
          · intro i h1 h2
            have := getD_swap ls 0 n n i (by omega)
            rw [getD_lt _ _ h1, getD_lt _ _ h2, getD_lt _ _ (by omega : n < ls.size)] at this
            rw [this, ite_eq_left (by omega : n < ls.size)]
            by_cases h4 : i = n
            · subst h4; rw [ite_eq_left rfl]
            · rw [ite_eq_right h4, ite_eq_right h4]
        rw [this]; exact hF
      · rw [ite_eq_right hk]; exact hF.move hn k
    set ls' := ls.swapIfInBounds k n with hls'
    set l1 := if k = n then l else l.map fun v => (⟨v.z, v.y.swapIfInBounds (37 + k) (37 + n)⟩ : R)
    have hn' : ls'.size = n + 1 := by simp [hls', hn]
    have hset : ∀ p, (∃ i < ls.size, ls.getD i 0 = p) ↔ ∃ i < ls'.size, ls'.getD i 0 = p := by
      intro p
      have hg := fun i => getD_swap ls 0 k n i (by omega)
      by_cases hk : k < ls.size
      · simp only [hk, if_true] at hg
        constructor
        · rintro ⟨i, hi, e⟩
          by_cases h1 : i = k
          · refine ⟨n, by omega, ?_⟩
            rw [hg]
            by_cases h2 : n = k
            · rw [ite_eq_left h2, h2, ← h1]; exact e
            · rw [ite_eq_right h2, ite_eq_left rfl, ← h1]; exact e
          · by_cases h2 : i = n
            · exact ⟨k, by omega, by rw [hg, ite_eq_left rfl, ← h2]; exact e⟩
            · exact ⟨i, by omega, by rw [hg, ite_eq_right h1, ite_eq_right h2]; exact e⟩
        · rintro ⟨i, hi, e⟩
          rw [hg] at e
          by_cases h1 : i = k
          · rw [ite_eq_left h1] at e; exact ⟨n, by omega, e⟩
          · rw [ite_eq_right h1] at e
            by_cases h2 : i = n
            · rw [ite_eq_left h2] at e; exact ⟨k, hk, e⟩
            · rw [ite_eq_right h2] at e; exact ⟨i, by omega, e⟩
      · simp only [hk, if_false] at hg
        rw [show ls'.size = ls.size by omega]
        simp only [hls', hg]
    have hUD' : ∀ p, p ∈ U ↔ p ∈ D ∨ ∃ i < ls'.size, ls'.getD i 0 = p := fun p => by
      rw [hUD, hset]
    set r := ls'.getD n 0 with hr
    have hrU : r ∈ U := (hUD' r).2 (Or.inr ⟨n, by omega, rfl⟩)
    have hDU : D ⊆ U := fun p hp => (hUD p).2 (Or.inl hp)
    have hstep := hmove.step hn' (hU r hrU) (fun p hp => hU p (hDU hp))
      (hdim D subset_rfl hDU) (fun y hy h0 => hdet y hy h0 r hrU)
      (decide (12 < (split r l1 ⟨[], [], []⟩).neg.length))
    refine ih ls'.pop _ (lim - cost) (insert r D) l' (by simp [hn']) (fun p => ?_) hstep
      (fun D' h1 h2 => hdim D' ((subset_insert _ _).trans h1) h2) (fun y hy h0 => hdet y hy
        fun j hj => h0 j (by rw [rowSet_insert]; exact mem_insert_of_mem hj)) h
    rw [hUD']
    have hsz : ls'.pop.size = n := by simp [hn']
    constructor
    · rintro (h1 | ⟨i, hi, e⟩)
      · exact Or.inl (mem_insert_of_mem h1)
      · by_cases h2 : i = n
        · subst h2; exact Or.inl (by rw [← e]; exact mem_insert_self _ _)
        · exact Or.inr ⟨i, by omega, by rw [getD_pop _ _ (by omega)]; exact e⟩
    · rintro (h1 | ⟨i, hi, e⟩)
      · rcases mem_insert.1 h1 with rfl | h1
        · exact Or.inr ⟨n, by omega, rfl⟩
        · exact Or.inl h1
      · exact Or.inr ⟨i, by omega, by rw [← e, getD_pop _ _ (by omega)]⟩

/-! ### The start -/

/-- The entries of a list are rows of the array, with their positions. -/
def OfRows (rows : Array Row) (l : List (ℕ × Row)) : Prop :=
  ∀ q ∈ l, q.1 < rows.size ∧ q.2 = rows.getD q.1 default

theorem isDual_spec (x : Array Int) (p : ℕ) : ∀ (l : List (ℕ × Row)) (m m' : Mask),
    (∀ q ∈ l, q.1 < 192) → isDual x p l m = some m' →
      (∀ q ∈ l, (q.1 = p → 0 < ev x q.2) ∧ (q.1 ≠ p → ev x q.2 = 0)) ∧
      ∀ i < 192, m'.has i = true ↔ m.has i = true ∨ ∃ q ∈ l, q.1 = i ∧ i ≠ p
  | [], m, m', _, h => by
    simp only [isDual, Option.some.injEq] at h
    subst h; simp
  | (q, r) :: l, m, m', hl, h => by
    unfold isDual at h
    have hl' : ∀ q ∈ l, q.1 < 192 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only at h
    by_cases hq : q = p
    · rw [ite_eq_left hq] at h
      by_cases hv : 0 < ev x r
      · rw [ite_eq_left hv] at h
        obtain ⟨h1, h2⟩ := isDual_spec x p l m m' hl' h
        refine ⟨fun q' hq' => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.1 hq' with rfl | hq'
          · exact ⟨fun _ => hv, fun h => absurd hq h⟩
          · exact h1 q' hq'
        · rw [h2 i hi]
          simp only [List.mem_cons, exists_eq_or_imp]
          exact or_congr_right ⟨Or.inr, fun h => h.resolve_left fun ⟨a, b⟩ => b (a ▸ hq)⟩
      · rw [ite_eq_right hv] at h; exact absurd h (by simp)
    · rw [ite_eq_right hq] at h
      by_cases hv : ev x r = 0
      · rw [ite_eq_left hv] at h
        obtain ⟨h1, h2⟩ := isDual_spec x p l _ m' hl' h
        refine ⟨fun q' hq' => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.1 hq' with rfl | hq'
          · exact ⟨fun h => absurd h hq, fun _ => hv⟩
          · exact h1 q' hq'
        · rw [h2 i hi, has_set _ _ _ (hl _ List.mem_cons_self) hi, Bool.or_eq_true,
            decide_eq_true_iff]
          simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
          refine or_congr_right (or_congr_left ⟨fun h => ⟨h.symm, fun e => hq (h ▸ e)⟩, fun h => h.1.symm⟩)
      · rw [ite_eq_right hv] at h; exact absurd h (by simp)

theorem values_spec (x : Array Int) (hx : x.size = 37) (rest : List (ℕ × Row)) :
    (values x rest).size = 37 + rest.length ∧ (∀ i < 37, (values x rest).getD i 0 = x.getD i 0) ∧
      ∀ i (h : i < rest.length), (values x rest).getD (37 + i) 0 = ev x (rest[i]).2 := by
  have key : ∀ (l : List (ℕ × Row)) (a : Array Int),
      l.foldl (fun a r => a.push (ev x r.2)) a = a ++ (l.map fun r => ev x r.2).toArray := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro a
      rw [List.foldl_cons, ih, List.map_cons]
      apply Array.ext'
      simp
  have e : values x rest = x ++ (rest.map fun r => ev x r.2).toArray := key rest x
  rw [e]
  refine ⟨by simp [hx], fun i hi => ?_, fun i hi => ?_⟩
  · rw [getD_lt _ _ (by simp; omega), getD_lt _ _ (by omega), Array.getElem_append_left (by omega)]
  · rw [getD_lt _ _ (by simp; omega), Array.getElem_append_right (by omega)]
    simp [hx]

theorem start_spec (front rest : List (ℕ × Row)) : ∀ (l : List (ℕ × Row)) (xs : List (Array Int))
    (t : List R), start front rest l xs = some t →
      (∀ q ∈ l, ∃ x z, x.size = 37 ∧ isDual x q.1 front ⟨0, 0, 0⟩ = some z ∧
        (⟨z, values x rest⟩ : R) ∈ t) ∧
      ∀ v ∈ t, ∃ q ∈ l, ∃ x z, x.size = 37 ∧ isDual x q.1 front ⟨0, 0, 0⟩ = some z ∧
        v = ⟨z, values x rest⟩
  | [], [], t, h => by
    simp only [start, Option.some.injEq] at h
    subst h; simp
  | (p, r) :: l, x :: xs, t, h => by
    unfold start at h
    by_cases hs : x.size ≠ 37
    · rw [ite_eq_left hs] at h; exact absurd h (by simp)
    rw [ite_eq_right hs] at h
    push Not at hs
    cases h1 : isDual x p front ⟨0, 0, 0⟩ with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some z =>
    cases h2 : start front rest l xs with
    | none => rw [h1, h2] at h; exact absurd h (by simp)
    | some t' =>
    rw [h1, h2] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨a, b⟩ := start_spec front rest l xs t' h2
    refine ⟨fun q hq => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨x, z, hs, h1, List.mem_cons_self⟩
      · obtain ⟨x', z', e1, e2, e3⟩ := a q hq
        exact ⟨x', z', e1, e2, List.mem_cons_of_mem _ e3⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨_, List.mem_cons_self, x, z, hs, h1, rfl⟩
      · obtain ⟨q, hq, e⟩ := b v hv
        exact ⟨q, List.mem_cons_of_mem _ hq, e⟩
  | [], _ :: _, t, h => by simp [start] at h
  | _ :: _, [], t, h => by simp [start] at h

/-- **The insertion program is correct.** Let `U` be the rows of both lists. If the dimension is
at most the number of rows in `front`, it is this number and the result covers the cone. -/
theorem cone_fine (M : Model E rows ws) {front rest : List (ℕ × Row)} {duals : List (Array Int)}
    {lim : ℕ} {l : List R} (h : cone front rest duals lim = some l) (hf : OfRows rows front)
    (hr : OfRows rows rest) (h192 : rows.size ≤ 192) {U : Finset ℕ}
    (hU : ∀ p, p ∈ U ↔ (∃ q ∈ front, q.1 = p) ∨ ∃ q ∈ rest, q.1 = p)
    (hd : dim E (rowSet ws U) ≤ front.length) :
    dim E (rowSet ws U) = front.length ∧ Fine M U #[] l := by
  classical
  unfold cone at h
  by_cases hnd : ¬(front.map (·.1)).Nodup
  · rw [ite_eq_left hnd] at h; exact absurd h (by simp)
  rw [ite_eq_right hnd] at h
  push Not at hnd
  cases hst : start front rest front duals with
  | none => rw [hst] at h; exact absurd h (by simp)
  | some l0 =>
  rw [hst] at h
  simp only at h
  obtain ⟨hs1, hs2⟩ := start_spec front rest front duals l0 hst
  have hf192 : ∀ q ∈ front, q.1 < 192 := fun q hq => lt_of_lt_of_le (hf q hq).1 h192
  set D : Finset ℕ := (front.map (·.1)).toFinset with hD
  have hmemD : ∀ p, p ∈ D ↔ ∃ q ∈ front, q.1 = p := fun p => by simp [hD]
  have hDU : D ⊆ U := fun p hp => (hU p).2 (Or.inl ((hmemD p).1 hp))
  have hcardD : D.card = front.length := by
    rw [hD, List.toFinset_card_of_nodup hnd, List.length_map]
  -- the meaning of a dual vector
  have hdual : ∀ {x : Array Int} {p : ℕ} {z : Mask}, isDual x p front ⟨0, 0, 0⟩ = some z →
      p ∈ D → 0 < M.val x (ws p) ∧ (∀ q ∈ D, q ≠ p → M.val x (ws q) = 0) ∧
        ∀ i < 192, z.has i = true ↔ i ∈ D ∧ M.val x (ws i) = 0 := by
    intro x p z hx hp
    obtain ⟨a, b⟩ := isDual_spec x p front _ z hf192 hx
    have hval : ∀ q ∈ front, ((ev x q.2 : ℤ) : ℝ) = M.val x (ws q.1) := fun q hq => by
      rw [(hf q hq).2]; exact M.row q.1 (hf q hq).1 x
    have h1 : 0 < M.val x (ws p) := by
      obtain ⟨q, hq, rfl⟩ := (hmemD p).1 hp
      rw [← hval q hq]; exact_mod_cast (a q hq).1 rfl
    have h2 : ∀ q ∈ D, q ≠ p → M.val x (ws q) = 0 := by
      intro q' hq' hne
      obtain ⟨q, hq, rfl⟩ := (hmemD q').1 hq'
      rw [← hval q hq]; exact_mod_cast (a q hq).2 hne
    refine ⟨h1, h2, fun i hi => ?_⟩
    rw [b i hi, has_empty]
    constructor
    · rintro (h | ⟨q, hq, rfl, hne⟩)
      · exact absurd h (by decide)
      · have := (hmemD q.1).2 ⟨q, hq, rfl⟩
        exact ⟨this, h2 _ this hne⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨q, hq, rfl⟩ := (hmemD i).1 h3
      exact Or.inr ⟨q, hq, rfl, fun e => h1.ne' (e ▸ h4)⟩
  -- a dual vector for each row
  have hex : ∀ p ∈ D, ∃ x z, x.size = 37 ∧ isDual x p front ⟨0, 0, 0⟩ = some z ∧
      (⟨z, values x rest⟩ : R) ∈ l0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (hmemD p).1 hp
    exact hs1 q hq
  choose! f g hf1 hf2 hf3 using hex
  have hinj : ∀ p ∈ D, ∀ q ∈ D, ws p = ws q → p = q := by
    intro p hp q hq e
    by_contra hne
    have h1 := (hdual (hf2 p hp) hp).1
    rw [e, (hdual (hf2 p hp) hp).2.1 q hq (Ne.symm hne)] at h1
    exact lt_irrefl _ h1
  let ix : J → ℕ := fun j => if h : ∃ p ∈ D, ws p = j then h.choose else 0
  have hix : ∀ p ∈ D, ix (ws p) = p := fun p hp => by
    have h : ∃ q ∈ D, ws q = ws p := ⟨p, hp, rfl⟩
    simp only [ix, dite_eq_left h]
    exact hinj _ h.choose_spec.1 _ hp h.choose_spec.2
  let v : J → J → ℝ := fun j => M.val (f (ix j))
  have hv : ∀ i ∈ rowSet ws D, v i ∈ E := fun i _ => M.mem _
  have hv1 : ∀ i ∈ rowSet ws D, 0 < v i i := rowSet_forall.2 fun p hp => by
    simp only [v, hix p hp]; exact (hdual (hf2 p hp) hp).1
  have hv0 : ∀ i ∈ rowSet ws D, ∀ j ∈ rowSet ws D, j ≠ i → v i j = 0 :=
    rowSet_forall.2 fun p hp => rowSet_forall.2 fun q hq hne => by
      simp only [v, hix p hp]
      exact (hdual (hf2 p hp) hp).2.1 q hq fun e => hne (by rw [e])
  have hcard : (rowSet ws D).card = front.length := by
    rw [rowSet, card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), hcardD]
  have hmono : ∀ {A B : Finset ℕ}, A ⊆ B → rowSet ws A ⊆ rowSet ws B := fun h =>
    image_subset_image h
  have hdimmono : ∀ {A B : Finset ℕ}, A ⊆ B → dim E (rowSet ws A) ≤ dim E (rowSet ws B) := by
    intro A B hAB
    let g : (rowSet ws B → ℝ) →ₗ[ℝ] (rowSet ws A → ℝ) :=
      LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, hmono hAB j.2⟩
    have : (E.map (res (rowSet ws B))).map g = E.map (res (rowSet ws A)) := by
      rw [← Submodule.map_comp]; rfl
    rw [dim, ← this]
    exact Submodule.finrank_map_le _ _
  have hdim : ∀ D', D ⊆ D' → D' ⊆ U → dim E (rowSet ws D') = front.length := by
    intro D' h1 h2
    have h3 := hdimmono h2
    have := (determined (hmono h1) v hv hv1 hv0 (by rw [hcard]; omega)).1
    rwa [hcard] at this
  have hdet := (determined (hmono hDU) v hv hv1 hv0 (by rw [hcard]; omega)).2
  refine ⟨hdim U hDU subset_rfl, ?_⟩
  have hvalues : ∀ x : Array Int, x.size = 37 → M.val (values x rest) = M.val x := fun x hx =>
    M.congr (values_spec x hx rest).2.1
  have hstart : Fine M D (rest.map (·.1)).toArray l0 := by
    refine ⟨fun w hw => ?_, ?_⟩
    · obtain ⟨q, hq, x, z, hx, hz, rfl⟩ := hs2 w hw
      have hqD := (hmemD q.1).2 ⟨q, hq, rfl⟩
      obtain ⟨d1, d2, d3⟩ := hdual hz hqD
      obtain ⟨v1, v2, v3⟩ := values_spec x hx rest
      constructor
      · simpa using v1
      · intro i hi
        have hi : i < rest.length := by simpa using hi
        show (((values x rest).getD (37 + i) 0 : ℤ) : ℝ) = M.val (values x rest) _
        rw [hvalues x hx, v3 i hi, getD_lt _ _ (by simpa using hi)]
        have h4 := hr _ (List.getElem_mem hi)
        rw [h4.2, M.row _ h4.1]; simp
      · intro p hp
        show 0 ≤ M.val (values x rest) _
        rw [hvalues x hx]
        by_cases h5 : p = q.1
        · rw [h5]; exact d1.le
        · exact (d2 p hp h5).ge
      · refine ⟨q.1, hqD, ?_⟩
        show M.val (values x rest) _ ≠ 0
        rw [hvalues x hx]; exact d1.ne'
      · show ∀ p < 192, z.has p = true ↔ p ∈ D ∧ M.val (values x rest) _ = 0
        rw [hvalues x hx]; exact d3
    · have hcov := covers_base v hv hv1 hv0
      refine ⟨?_, ?_, fun y hy => ?_⟩
      · rintro a ⟨_, _, rfl⟩; exact M.mem _
      · rintro a ⟨w, hw, rfl⟩
        obtain ⟨q, hq, x, z, hx, hz, rfl⟩ := hs2 w hw
        have hqD := (hmemD q.1).2 ⟨q, hq, rfl⟩
        obtain ⟨d1, d2, d3⟩ := hdual hz hqD
        rw [hvalues x hx]
        refine rowSet_forall.2 fun p hp => ?_
        by_cases h5 : p = q.1
        · rw [h5]; exact d1.le
        · exact (d2 p hp h5).ge
      · obtain ⟨_, ⟨i, hi, rfl⟩, c, hc, h⟩ := hcov.ray y hy
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
        refine ⟨_, ⟨_, hf3 p hp, rfl⟩, c, hc, ?_⟩
        show ∀ j ∈ rowSet ws D, y j = c * M.val (values (f p) rest) j
        rw [hvalues _ (hf1 p hp)]
        intro j hj
        rw [h j hj]
        simp only [v, hix p hp]
  refine insertRows_fine (d := front.length) (fun p hp => ?_) rest.length _ l0 lim D l (by simp)
    (fun p => ?_) hstart hdim (fun y hy h0 p hp => hdet y hy h0 _ (mem_image_of_mem ws hp)) h
  · rcases (hU p).1 hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact hf192 q hq
    · exact lt_of_lt_of_le (hr q hq).1 h192
  · rw [hU, hmemD]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
      exact ⟨i, by simpa using hi, by rw [getD_lt _ _ (by simpa using hi)]; simp⟩
    · rintro ⟨i, hi, e⟩
      have hi' : i < rest.length := by simpa using hi
      rw [getD_lt _ _ hi] at e
      exact ⟨_, List.getElem_mem hi', by simpa using e⟩

/-- The rays of the cone all have an entry with their zero set. -/
theorem Fine.ray {U : Finset ℕ} {l : List R} (h : Fine M U #[] l) {y : J → ℝ}
    (hy : Cone.Ray E (rowSet ws U) y) :
    ∃ v ∈ l, Is M U #[] v ∧ ∀ p < 192, v.z.has p = true ↔ p ∈ U ∧ y (ws p) = 0 := by
  obtain ⟨_, ⟨v, hv, rfl⟩, c, hc, h1⟩ := h.covers.ray y hy
  refine ⟨v, hv, h.real v hv, fun p hp => ?_⟩
  rw [(h.real v hv).zero p hp]
  refine and_congr_right fun h2 => ?_
  rw [h1 _ (mem_image_of_mem ws h2), mul_eq_zero, or_iff_right hc.ne']

end NineSites.Topo
