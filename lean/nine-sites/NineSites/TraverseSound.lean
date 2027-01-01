import NineSites.VisitSound

set_option autoImplicit false

/-! # Soundness of the traversal program -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Sep

variable {E : Submodule ℝ (Fin 192 → ℝ)} {rows : Array Row}

/-- The zero sets of the recorded rays. -/
def recs (l : List Item) : Set (Finset (Fin 192)) := {Z | ∃ r ∈ l, Z = r.1.toSet}

theorem recs_mono {l l' : List Item} (h : ∀ r ∈ l, r ∈ l') : recs l ⊆ recs l' :=
  fun _ ⟨r, hr, e⟩ => ⟨r, h r hr, e⟩

/-- What is known about a state. -/
structure Inv (M : Model E rows pos) (w : Mask) (d : ℕ) (G : List Sym) (s : St) : Prop where
  known : ∀ m, s.known.contains m = true → ∃ A ∈ recs s.reps, Sim (gens G) A m.toSet
  reps : ∀ r ∈ s.reps, IsItem M w r
  stack : ∀ k, ∀ q ∈ s.stacks.getD k [], q.1 ∈ s.reps
  done : ∀ c, s.done.contains c = true → (∃ r ∈ s.reps, r.1 = c) ∧
    Seen E w.toSet (gens G) (recs s.reps) c.toSet ∧ ∃ y, Cone.Ray E w.toSet y ∧ zset w.toSet y = c.toSet
  dim : ∀ c, s.done.contains c = true → Cone.dim E w.toSet = d

theorem getD_modify {α : Type} (a : Array α) (f : α → α) (i k : ℕ) (d : α) :
    (a.modify i f).getD k d = if i = k ∧ k < a.size then f (a.getD k d) else a.getD k d := by
  by_cases hk : k < a.size
  · rw [getD_lt _ _ (by simpa using hk), getD_lt _ _ hk, Array.getElem_modify]
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left ⟨h, hk⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
  · rw [getD_ge _ _ (by simpa using hk), getD_ge _ _ (by omega), ite_eq_right fun h => hk h.2]

theorem getD_setIf {α : Type} (a : Array α) (i k : ℕ) (v d : α) :
    (a.setIfInBounds i v).getD k d = if i = k ∧ k < a.size then v else a.getD k d := by
  by_cases hk : k < a.size
  · rw [getD_lt _ _ (by simpa using hk), getD_lt _ _ hk, Array.getElem_setIfInBounds]
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left ⟨h, hk⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
  · rw [getD_ge _ _ (by simpa using hk), getD_ge _ _ (by omega), ite_eq_right fun h => hk h.2]

theorem foldl_insert : ∀ (l : List Mask) (t : Std.HashSet Mask) (m : Mask),
    (l.foldl (·.insert ·) t).contains m = true → m ∈ l ∨ t.contains m = true
  | [], t, m, h => Or.inr h
  | x :: l, t, m, h => by
    rcases foldl_insert l _ m h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h

/-! ### Images -/

theorem mem_images {e : Env} {m n : Mask} (h : n ∈ e.images m) : n = m ∨ ∃ g ∈ e.G, n = g.act m := by
  unfold Env.images at h
  split at h
  · have key : ∀ (l : List Sym) (t : Std.HashSet Mask),
        (l.foldl (fun (s : Std.HashSet Mask) g => s.insert (g.act m)) t).contains n = true →
        t.contains n = true ∨ ∃ g ∈ l, n = g.act m := by
      intro l
      induction l with
      | nil => exact fun t h => Or.inl h
      | cons g l ih =>
        intro t h
        rcases ih _ h with h | ⟨g', hg', e⟩
        · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h
          · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', e⟩
    rw [Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem] at h
    rcases key _ _ h with h | h
    · left
      change ((∅ : Std.HashSet Mask).insert m).contains n = true at h
      rw [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false] at h
      exact (eq_of_beq h).symm
    · exact Or.inr h
  · have key : ∀ (l : List Sym) (t : List Mask), n ∈ l.foldl (fun l g =>
        let n := g.act m; if l.contains n then l else n :: l) t → n ∈ t ∨ ∃ g ∈ l, n = g.act m := by
      intro l
      induction l with
      | nil => exact fun t h => Or.inl h
      | cons g l ih =>
        intro t h
        rcases ih _ h with h | ⟨g', hg', e⟩
        · simp only at h
          split_ifs at h
          · exact Or.inl h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
            · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', e⟩
    rcases key _ _ h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr h

theorem canon_spec (G : List Sym) (m : Mask) :
    (canon G m).1 = m ∨ ∃ g ∈ G, (canon G m).1 = g.act m := by
  have key : ∀ (l : List Sym) (b : Mask × ℕ), (b.1 = m ∨ ∃ g ∈ G, b.1 = g.act m) → (∀ g ∈ l, g ∈ G) →
      let r := l.foldl (fun (b, k) g => let n := g.act m; if n.lt b then (n, 1) else if n == b then
        (b, k + 1) else (b, k)) b
      r.1 = m ∨ ∃ g ∈ G, r.1 = g.act m := by
    intro l
    induction l with
    | nil => exact fun b h _ => h
    | cons g l ih =>
      intro b h hl
      refine ih _ ?_ fun g hg => hl g (List.mem_cons_of_mem _ hg)
      simp only
      split_ifs
      · exact Or.inr ⟨g, hl g List.mem_cons_self, rfl⟩
      · exact h
      · exact h
  exact key G (m, 0) (Or.inl rfl) fun _ h => h

/-! ### Recording -/

/-- What a step may do to a state. -/
structure Grows (s s' : St) : Prop where
  reps : ∀ r ∈ s.reps, r ∈ s'.reps
  done : s'.done = s.done

theorem Grows.refl (s : St) : Grows s s := ⟨fun _ h => h, rfl⟩

theorem Grows.trans {s s' s'' : St} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' :=
  ⟨fun r hr => h'.reps r (h.reps r hr), h'.done.trans h.done⟩

variable {M : Model E rows pos} {w : Mask} {d : ℕ} {G : List Sym}

theorem add_spec (e : Env) {s : St} (hs : Inv M w d G s) {z : Mask} {x : Array Int}
    (hx : IsItem M w (z, x)) (size : ℕ) (ims : List Mask)
    (hi : ∀ m ∈ ims, Sim (gens G) z.toSet m.toSet) :
    Inv M w d G (e.add s z x size ims) ∧ Grows s (e.add s z x size ims) ∧
      (z, x) ∈ (e.add s z x size ims).reps := by
  obtain ⟨known, reps, done, stk, pending, aim, cover⟩ := s
  have hsub : ∀ r ∈ reps, r ∈ (z, x) :: reps := fun r hr => List.mem_cons_of_mem _ hr
  refine ⟨⟨fun m hm => ?_, fun r hr => ?_, fun k q hq => ?_, fun c hc => ?_, hs.dim⟩,
    ⟨hsub, rfl⟩, List.mem_cons_self⟩
  · rcases foldl_insert _ _ _ hm with h | h
    · exact ⟨_, ⟨(z, x), List.mem_cons_self, rfl⟩, hi m h⟩
    · obtain ⟨A, hA, h1⟩ := hs.known m h
      exact ⟨A, recs_mono hsub hA, h1⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hx
    · exact hs.reps r hr
  · change q ∈ (stk.modify _ _).getD k [] at hq
    rw [getD_modify] at hq
    split_ifs at hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_cons_self
      · exact hsub _ (hs.stack k q hq)
    · exact hsub _ (hs.stack k q hq)
  · obtain ⟨⟨r, hr, h1⟩, h2, h3⟩ := hs.done c hc
    exact ⟨⟨r, hsub r hr, h1⟩, h2.mono (recs_mono hsub), h3⟩

theorem note_spec {e : Env} (he : e.G = G) (hG : Auts E w G) {s : St} (hs : Inv M w d G s) {z : Mask}
    {y : Unit → Array Int} (hy : IsItem M w (z, y ())) :
    Inv M w d G (e.note s z y) ∧ Grows s (e.note s z y) ∧
      ∃ A ∈ recs (e.note s z y).reps, Sim (gens G) A z.toSet := by
  have hself : ∀ (size : ℕ) (ims : List Mask), (∀ m ∈ ims, Sim (gens G) z.toSet m.toSet) →
      Inv M w d G (e.add s z (y ()) size ims) ∧ Grows s (e.add s z (y ()) size ims) ∧
        ∃ A ∈ recs (e.add s z (y ()) size ims).reps, Sim (gens G) A z.toSet := by
    intro size ims hi
    obtain ⟨h1, h2, h3⟩ := add_spec e hs hy size ims hi
    exact ⟨h1, h2, _, ⟨_, h3, rfl⟩, Sim.refl _⟩
  unfold Env.note
  by_cases h : s.known.contains z = true
  · rw [ite_eq_left h]; exact ⟨hs, Grows.refl s, hs.known z h⟩
  rw [ite_eq_right h]
  by_cases hb : e.big = true
  · rw [ite_eq_left hb]
    have hc : Sim (gens G) z.toSet (canon e.G z).1.toSet := by
      rcases canon_spec e.G z with h | ⟨g, hg, h⟩
      · rw [h]; exact Sim.refl _
      · rw [h]; exact sim_act hG (he ▸ hg) z
    simp only
    by_cases hk : s.known.contains (canon e.G z).1 = true
    · rw [ite_eq_left hk]
      obtain ⟨A, hA, h1⟩ := hs.known _ hk
      exact ⟨hs, Grows.refl s, A, hA, h1.trans hc.symm⟩
    · rw [ite_eq_right hk]
      exact hself _ _ fun m hm => by rw [List.mem_singleton.1 hm]; exact hc
  · rw [ite_eq_right hb]
    refine hself _ _ fun m hm => ?_
    rcases mem_images hm with rfl | ⟨g, hg, rfl⟩
    · exact Sim.refl _
    · exact sim_act hG (he ▸ hg) z

/-- A positive multiple of `c t - a x`. -/
theorem join_item {x t : Array Int} (hx : x.size = 37) (ht : t.size = 37) {a c : ℤ} {z : Mask}
    (h : Cand E w.toSet z.toSet fun j => c * M.val t j - a * M.val x j) :
    IsItem M w (z, join (-a) c t x) := by
  obtain ⟨hsz, b, hb, hent⟩ := join_spec (-a) c t x (by rw [hx, ht])
  have hval : ∀ j, M.val (join (-a) c t x) j = b * (c * M.val t j - a * M.val x j) := by
    intro j
    have := M.lin t x (join (-a) c t x) 1 (b * -a) (b * c) (fun i _ => by rw [hent i]; push_cast; ring) j
    linear_combination this
  refine ⟨hsz.trans ht, M.mem _, fun j hj => ?_, ?_, ?_⟩
  · rw [hval]; exact mul_nonneg hb.le (h.nonneg j hj)
  · obtain ⟨j, hj, hne⟩ := h.ne
    exact ⟨j, hj, by rw [hval]; exact mul_ne_zero hb.ne' hne⟩
  · rw [← h.zero]
    ext j
    rw [mem_zset, mem_zset, hval, mul_eq_zero, or_iff_right hb.ne']

theorem visit_spec {e : Env} (he : e.G = G) (hG : Auts E w G) {z : Mask} {x : Array Int}
    (hx : IsItem M w (z, x)) {v : ℤ} {p : ℕ} {r : Row} {xs : List (Int × ℕ × Row)}
    (hxs : ∀ q ∈ (v, p, r) :: xs, 0 < q.1 ∧ (q.1 : ℝ) = M.val x (pos q.2.1) ∧ q.2.1 < 192 ∧
      ∀ t, ((ev t q.2.2 : ℤ) : ℝ) = M.val t (pos q.2.1))
    (hall : ∀ q < 192, w.has q = true ∧ 0 < M.val x (pos q) ↔ ∃ u ∈ (v, p, r) :: xs, u.2.1 = q) :
    ∀ (l : List Item) (s : St), (∀ it ∈ l, IsItem M z it) → Inv M w d G s →
      Inv M w d G (e.visit x v p r xs l s) ∧ Grows s (e.visit x v p r xs l s) ∧
        ∀ it ∈ l, Near w.toSet (gens G) (recs (e.visit x v p r xs l s).reps) (M.val x) (M.val it.2)
  | [], s, _, hs => ⟨hs, Grows.refl s, by simp⟩
  | (y, t) :: l, s, hl, hs => by
    obtain ⟨ht37, ht⟩ := hl _ List.mem_cons_self
    simp only at ht37 ht
    obtain ⟨hx37, hx⟩ := hx
    simp only at hx37 hx
    obtain ⟨v0, v1, p192, v2⟩ := hxs _ List.mem_cons_self
    simp only at v0 v1 p192 v2
    have hvp : (v : ℝ) * M.val t (pos p) - (ev t r : ℤ) * M.val x (pos p) = 0 := by
      rw [v2, ← v1]; ring
    have hinit : Least (fun q => M.val t (pos q)) (fun q => M.val x (pos q)) (· = p) (ev t r) v
        ((⟨0, 0, 0⟩ : Mask).set p) := by
      refine ⟨v0, ?_, fun q hq => ?_, p, rfl, hvp⟩
      · rintro q rfl; exact hvp.ge
      · rw [has_set _ _ _ p192 hq, has_empty, Bool.false_or, decide_eq_true_iff]
        exact ⟨fun h => ⟨h, h ▸ hvp⟩, And.left⟩
    have hleast := ratio_spec t xs _ _ _ _ hinit
      (by rintro q rfl; rw [← v1]; exact_mod_cast v0) fun q hq => by
        obtain ⟨a1, a2, a3, a4⟩ := hxs q (List.mem_cons_of_mem _ hq)
        exact ⟨a2, a1, a4 t, a3⟩
    unfold Env.visit
    generalize ratio t xs (ev t r) v ((⟨0, 0, 0⟩ : Mask).set p) = acm at hleast ⊢
    obtain ⟨a, c, m⟩ := acm
    simp only at hleast ⊢
    have hQ : ∀ q < 192, (q = p ∨ ∃ u ∈ xs, u.2.1 = q) ↔ w.has q = true ∧ 0 < M.val x (pos q) := by
      intro q hq
      rw [hall q hq]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact or_congr_left eq_comm
    have hc : (0 : ℝ) < c := by exact_mod_cast hleast.pos
    have hzsub : ∀ j ∈ z.toSet, j ∈ w.toSet := fun j hj => hx.sub hj
    have hzx : ∀ j ∈ w.toSet, (j ∈ z.toSet ↔ M.val x j = 0) := fun j hj => by
      rw [← hx.zero, mem_zset]; exact and_iff_right hj
    have hpos : ∀ j ∈ w.toSet, j ∉ z.toSet → (j.val = p ∨ ∃ u ∈ xs, u.2.1 = j.val) := by
      intro j hj hz
      rw [hQ _ j.isLt, pos_eq]
      exact ⟨mem_toSet.1 hj, lt_of_le_of_ne (hx.nonneg j hj) fun h => hz ((hzx j hj).2 h.symm)⟩
    -- the neighbor
    have hcand : Cand E w.toSet (y.join m).toSet fun j => c * M.val t j - a * M.val x j := by
      refine ⟨E.sub_mem (E.smul_mem _ ht.mem) (E.smul_mem _ hx.mem), fun j hj => ?_, ?_, ?_⟩
      · by_cases hz : j ∈ z.toSet
        · rw [(hzx j hj).1 hz, mul_zero, sub_zero]; exact mul_nonneg hc.le (ht.nonneg j hz)
        · have := hleast.nonneg _ (hpos j hj hz)
          rwa [pos_eq] at this
      · obtain ⟨j, hj, hne⟩ := ht.ne
        refine ⟨j, hzsub j hj, ?_⟩
        rw [(hzx j (hzsub j hj)).1 hj, mul_zero, sub_zero]
        exact mul_ne_zero hc.ne' hne
      · ext j
        rw [mem_zset, toSet_join, mem_union]
        by_cases hz : j ∈ z.toSet
        · have hj := hzsub j hz
          have h1 : ¬ m.has j.val = true := by
            rw [hleast.zero _ j.isLt]
            rintro ⟨h1, -⟩
            have h2 := ((hQ _ j.isLt).1 h1).2
            rw [pos_eq, (hzx j hj).1 hz] at h2
            exact lt_irrefl _ h2
          rw [(hzx j hj).1 hz, mul_zero, sub_zero, mul_eq_zero, or_iff_right hc.ne',
            mem_toSet (m := m), or_iff_left h1, ← ht.zero, mem_zset]
          exact ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨hj, h.2⟩⟩
        · have h1 : j ∉ y.toSet := fun h => hz (ht.sub h)
          rw [or_iff_right h1, mem_toSet (m := m), hleast.zero _ j.isLt, pos_eq]
          constructor
          · exact fun ⟨h2, h3⟩ => ⟨hpos j h2 hz, h3⟩
          · rintro ⟨h2, h3⟩
            exact ⟨mem_toSet.2 ((hQ _ j.isLt).1 h2).1, h3⟩
    obtain ⟨n1, n2, A, hA, n3⟩ := note_spec he hG hs (z := y.join m) (y := fun _ => join (-a) c t x)
      (join_item hx37 ht37 hcand)
    obtain ⟨i1, i2, i3⟩ := visit_spec he hG ⟨hx37, hx⟩ hxs hall l
      (e.note s (y.join m) fun _ => join (-a) c t x) (fun it hit => hl it (List.mem_cons_of_mem _ hit)) n1
    refine ⟨i1, n2.trans i2, fun it hit => ?_⟩
    rcases List.mem_cons.1 hit with rfl | hit
    · obtain ⟨q, hq, h0⟩ := hleast.some
      have hq192 : q < 192 := by
        rcases hq with rfl | ⟨u, hu, rfl⟩
        · exact p192
        · exact (hxs u (List.mem_cons_of_mem _ hu)).2.2.1
      obtain ⟨q1, q2⟩ := (hQ q hq192).1 hq
      refine ⟨a, c, hc, hcand.nonneg, ⟨pos q, (mem_mask hq192).2 q1, q2.ne', h0⟩, A,
        recs_mono i2.reps hA, ?_⟩
      rw [hcand.zero]; exact n3
    · exact i3 it hit

/-! ### Stopping -/

/-- The parameters fit together. -/
structure Env.Fits (e : Env) (M : Model E rows pos) (w : Mask) (d : ℕ) (G : List Sym) : Prop where
  rowsEq : e.rows = rows
  wsEq : e.ws = (bits rows.size w).map fun p => (p, rows.getD p default)
  dEq : e.d = d
  GEq : e.G = G
  size : rows.size ≤ 192
  sub : InRows rows w
  auts : Auts E w G
  two : 2 ≤ d
  inside : ∃ x0 ∈ E, ∀ j ∈ w.toSet, 0 < x0 j

theorem stops_spec {e : Env} (he : e.Fits M w d G) {s : St} (hs : Inv M w d G s) {b : ℕ}
    (h : e.stops s b = true) : Sound M w d G s.reps := by
  unfold Env.stops at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hv, hseal⟩ := h
  set L := e.left s with hL
  have hvan : Vanishes (Cx L) (e.d - 2) := by
    rw [Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · obtain ⟨v, hv⟩ := exists_mem hv
      exact vanishes_core fun m hm => (meetAll_eq L _ _ _ m hm).1 hv
    · exact proveIn_sound _ _ _ _ (by simpa using hv)
  rw [he.dEq] at hvan
  unfold Env.sealed at hseal
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Std.HashSet.contains_ofList] at hseal
  obtain ⟨⟨⟨r0, hr0, hd0, hn0⟩, hall⟩, hcl⟩ := hseal
  have hdim := hs.dim _ hd0
  have hmem : ∀ {m : Mask}, L.contains m = true → m ∈ L := fun h => by simpa using h
  refine ⟨hdim, hs.reps, fun u hu => ?_⟩
  obtain ⟨x0, hx0, h0⟩ := he.inside
  have key := walk_complete (P := recs s.reps)
    (D := {Z | ∃ r ∈ s.reps, s.done.contains r.1 = true ∧ Z = r.1.toSet})
    (H := {Z | Z ∈ L.map Mask.toSet}) he.auts.gens hx0 h0 (by rw [hdim]; exact he.two) ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ (by rw [hdim]; exact hvan) hu
  · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := key
    exact ⟨r, hr, h1⟩
  · rintro _ ⟨r, hr, rfl⟩; exact ⟨_, (hs.reps r hr).2⟩
  · rintro _ ⟨r, hr, _, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro _ ⟨r, hr, hd, rfl⟩; exact (hs.done _ hd).2.1
  · rintro _ ⟨r, hr, hd, rfl⟩; exact (hs.done _ hd).2.2
  · rintro _ ⟨r, hr, rfl⟩
    rcases hall r hr with h1 | h1
    · exact Or.inl ⟨r, hr, h1, rfl⟩
    · exact Or.inr (List.mem_map_of_mem (hmem h1))
  · intro Z hZ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
    obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 hm
    split_ifs at h1
    · simp at h1
    · refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
      rcases mem_images h1 with rfl | ⟨g, hg, rfl⟩
      · exact Sim.refl _
      · exact sim_act he.auts (he.GEq ▸ hg) _
  · rintro γ ⟨g, hg, hrep⟩ Z hZ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hZ
    rw [← hrep]
    exact List.mem_map_of_mem (hmem (hcl m hm g (he.GEq ▸ hg)))
  · refine ⟨_, ⟨r0, hr0, hd0, rfl⟩, fun h1 => ?_⟩
    obtain ⟨m, hm, h2⟩ := List.mem_map.1 h1
    rw [toSet_inj h2] at hm
    have : L.contains r0.1 = true := by simpa using hm
    rw [hn0] at this
    exact absurd this (by decide)

/-! ### The loop -/

/-- A recursive call is correct. -/
def Works (M : Model E rows pos) (rec : Solver) : Prop :=
  ∀ (w : Mask) (d : ℕ) (G : List Sym) (f f' : Frame) (ans : List Item), InRows rows w →
    Cone.dim E w.toSet ≤ d → Auts E w G → (∃ x0 ∈ E, ∀ j ∈ w.toSet, 0 < x0 j) →
    rec w d G f = (some ans, f') → Sound M w d G ans

theorem run_spec {e : Env} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) {rec : Solver}
    (hrec : Works M rec) : ∀ (fuel : ℕ) (s : St) (f f' : Frame) (ans : List Item), Inv M w d G s →
      e.run rec fuel s f = (some ans, f') → Sound M w d G ans := by
  intro fuel
  induction fuel with
  | zero => intro s f f' ans _ h; simp [Env.run] at h
  | succ fuel ih =>
    intro s f f' ans hs h
    unfold Env.run at h
    split at h
    · split at h
      · rename_i hst
        rw [Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]; exact stops_spec he hs hst
      · simp at h
    rename_i k _
    dsimp only at h
    split at h
    · rename_i hst
      rw [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]
      unfold Env.stopNow at hst
      split at hst
      · exact stops_spec he hs hst
      · exact absurd hst (by decide)
    generalize (if (s.ready e k).isSome then s.pending * 85 / 100 else s.aim) = aim at h
    split at h
    · simp at h
    rename_i z x size tl hst
    have hz : (z, x) ∈ s.reps := hs.stack k ((z, x), size) (by rw [hst]; exact List.mem_cons_self)
    have hx := hs.reps _ hz
    obtain ⟨hx37, hxc⟩ := id hx
    simp only at hx37 hxc
    have hzw : ∀ j ∈ z.toSet, j ∈ w.toSet := fun j hj => hxc.sub hj
    have hdz := hxc.dim
    have hzr : InRows rows z := fun p hp h1 =>
      he.sub p hp ((mem_mask hp).1 (hzw _ ((mem_mask hp).2 h1)))
    have htl : ∀ k', ∀ q ∈ (s.stacks.setIfInBounds k tl).getD k' [], q.1 ∈ s.reps := by
      intro k' q hq
      rw [getD_setIf] at hq
      split_ifs at hq with h1
      · exact hs.stack k q (by rw [hst]; exact List.mem_cons_of_mem _ hq)
      · exact hs.stack k' q hq
    generalize hsol : solve e.rows z (e.d - 1) (if k < 128 then 320000 else 6500000) f = sol at h
    split at h
    · -- postponed
      refine ih _ _ f' ans ?_ h
      refine ⟨hs.known, hs.reps, fun k' q hq => ?_, hs.done, hs.dim⟩
      change q ∈ ((s.stacks.setIfInBounds k tl).modify _ _).getD k' [] at hq
      rw [getD_modify] at hq
      split_ifs at hq
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hz
        · exact htl k' q hq
      · exact htl k' q hq
    -- the tangent cone
    have hG' : Auts E z (e.G.filter fun g => g.act z == z) := fun g hg => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
      exact ⟨(he.auts g (he.GEq ▸ h1)).1, eq_of_beq h2⟩
    have hx0 : ∃ x0 ∈ E, ∀ j ∈ z.toSet, 0 < x0 j := by
      obtain ⟨x0, h1, h2⟩ := he.inside
      exact ⟨x0, h1, fun j hj => h2 j (hzw j hj)⟩
    have hd' : Cone.dim E z.toSet ≤ d - 1 := by omega
    generalize hans : e.deep rec z sol = a2 at h
    obtain ⟨a2, f2⟩ := a2
    dsimp only at h
    split at h
    swap
    · simp at h
    rename_i l
    have hl : Sound M z (d - 1) (e.G.filter fun g => g.act z == z) l := by
      obtain ⟨a1, f1⟩ := sol
      cases a1 with
      | some l' =>
        simp only [Env.deep, Prod.mk.injEq, Option.some.injEq] at hans
        obtain ⟨rfl, -⟩ := hans
        rw [he.rowsEq, he.dEq] at hsol
        exact solve_sound M he.size hzr hd' _ hsol
      | none =>
        simp only [Env.deep, he.dEq] at hans
        exact hrec z (d - 1) _ f1 f2 l hzr hd' hG' hx0 hans
    have hray : Cone.Ray E w.toSet (M.val x) := hdz.2 (by have := hl.dim; have := he.two; omega)
    have hdw : Cone.dim E w.toSet = d := by have := hl.dim; have := he.two; omega
    split at h
    swap
    · simp at h
    rename_i v p r xs hxs
    have hmem : ∀ q : ℤ × ℕ × Row, q ∈ (v, p, r) :: xs ↔ (q.2.1 < rows.size ∧ w.has q.2.1 = true) ∧
        q.2.2 = rows.getD q.2.1 default ∧ 0 < ev x q.2.2 ∧ q.1 = ev x q.2.2 := by
      intro q
      rw [← hxs, List.mem_filterMap, he.wsEq]
      constructor
      · rintro ⟨a, ha, h1⟩
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 ha
        dsimp only at h1
        split_ifs at h1 with h2
        simp only [Option.some.injEq] at h1
        rw [← h1]
        exact ⟨mem_bits.1 hp', rfl, h2, rfl⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨q.2, List.mem_map.2 ⟨q.2.1, mem_bits.2 h1, ?_⟩, ?_⟩
        · rw [← h2]
        · rw [ite_eq_left h3, ← h4]
    have hxs' : ∀ q ∈ (v, p, r) :: xs, 0 < q.1 ∧ (q.1 : ℝ) = M.val x (pos q.2.1) ∧ q.2.1 < 192 ∧
        ∀ t, ((ev t q.2.2 : ℤ) : ℝ) = M.val t (pos q.2.1) := by
      intro q hq
      obtain ⟨⟨h1, _⟩, h2, h3, h4⟩ := (hmem q).1 hq
      have h5 : ∀ t, ((ev t q.2.2 : ℤ) : ℝ) = M.val t (pos q.2.1) := fun t => by
        rw [h2]; exact M.row _ h1 t
      exact ⟨h4 ▸ h3, by rw [h4]; exact h5 x, lt_of_lt_of_le h1 he.size, h5⟩
    have hall : ∀ q < 192, w.has q = true ∧ 0 < M.val x (pos q) ↔
        ∃ u ∈ (v, p, r) :: xs, u.2.1 = q := by
      intro q hq
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := he.sub q hq h1
        refine ⟨(ev x (rows.getD q default), q, rows.getD q default),
          (hmem _).2 ⟨⟨h3, h1⟩, rfl, ?_, rfl⟩, rfl⟩
        rw [← M.row q h3] at h2
        exact_mod_cast h2
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨h1, h2, _, _⟩ := hxs' u hu
        refine ⟨((hmem u).1 hu).1.2, ?_⟩
        rw [← h2]; exact_mod_cast h1
    have hs' : Inv M w d G ⟨s.known, s.reps, s.done, s.stacks.setIfInBounds k tl, s.pending - size,
        aim, bump false e.rows.size (e.closure z) s.cover⟩ :=
      ⟨hs.known, hs.reps, htl, hs.done, hs.dim⟩
    obtain ⟨v1, v2, v3⟩ := visit_spec he.GEq he.auts hx hxs' hall l _ hl.item hs'
    refine ih _ f2 f' ans ?_ h
    refine ⟨v1.known, v1.reps, v1.stack, fun c hc => ?_, fun _ _ => hdw⟩
    dsimp only at hc
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc
    · refine ⟨⟨_, v2.reps _ hz, rfl⟩, ?_, _, hray, hxc.zero⟩
      exact seen_of_near he.auts.gens hray hxc.zero hG' (by
        rintro γ ⟨g, hg, hr⟩
        exact ⟨g, he.GEq ▸ (List.mem_filter.1 hg).1, hr⟩) hl v3
    · exact v1.done c hc

theorem zeroSet_spec (x : Array Int) (X : ℕ → ℝ) : ∀ (l : List (ℕ × Row)) (m z : Mask),
    (∀ q ∈ l, q.1 < 192 ∧ ((ev x q.2 : ℤ) : ℝ) = X q.1) → zeroSet x l m = some z →
      (∀ q ∈ l, 0 ≤ X q.1) ∧ ∀ p < 192, z.has p = true ↔ m.has p = true ∨ (∃ q ∈ l, q.1 = p) ∧ X p = 0
  | [], m, z, _, h => by
    simp only [zeroSet, Option.some.injEq] at h
    subst h; simp
  | (p, r) :: l, m, z, hl, h => by
    obtain ⟨h1, h2⟩ := hl _ List.mem_cons_self
    simp only at h1 h2
    unfold zeroSet at h
    dsimp only at h
    split_ifs at h with h3 h4
    all_goals
      obtain ⟨a, b⟩ := zeroSet_spec x X l _ z (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h
      have h5 : 0 ≤ X p := by rw [← h2]; exact_mod_cast not_lt.1 h3
      refine ⟨fun q hq => ?_, fun p' hp' => ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact h5
        · exact a q hq
      rw [b p' hp']
      simp only [List.mem_cons, exists_eq_or_imp]
    · have h6 : X p = 0 := by rw [← h2, h4]; norm_num
      rw [has_set _ _ _ h1 hp', Bool.or_eq_true, decide_eq_true_iff]
      constructor
      · rintro ((h | rfl) | ⟨h, h7⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, h6⟩
        · exact Or.inr ⟨Or.inr h, h7⟩
      · rintro (h | ⟨rfl | h, h7⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h, h7⟩
    · have h6 : X p ≠ 0 := by rw [← h2]; exact_mod_cast h4
      refine or_congr_right (and_congr_left fun h7 => ⟨Or.inr, fun h => h.resolve_left ?_⟩)
      rintro rfl; exact h6 h7

theorem enum_sound (M : Model E rows pos) (h192 : rows.size ≤ 192) : ∀ (n lim : ℕ),
    Works M (enum rows lim n) := by
  intro n
  induction n with
  | zero => intro lim w d G f f' ans _ _ _ _ h; simp [enum] at h
  | succ n ih =>
    intro lim w d G f f' ans hw hd hG hin h
    unfold enum at h
    generalize hsol : (if lim = 0 then (none, f) else solve rows w d lim f) = sol at h
    obtain ⟨a1, f1⟩ := sol
    dsimp only at h
    cases a1 with
    | some l =>
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      split_ifs at hsol
      · simp at hsol
      · exact solve_sound M h192 hw hd G hsol
    | none =>
      dsimp only at h
      generalize seedRay rows _ w d 24 f1 0 #[] = fx at h
      obtain ⟨f2, x⟩ := fx
      dsimp only at h
      split at h
      · simp at h
      rename_i z hz
      split at h
      · simp at h
      rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_iff, not_or, not_lt, not_not, beq_iff_eq] at hc
      obtain ⟨⟨hd2, hx37⟩, hzw⟩ := hc
      have hin' : ∀ q ∈ (bits rows.size w).map (fun p => (p, rows.getD p default)),
          q.1 < 192 ∧ ((ev x q.2 : ℤ) : ℝ) = M.val x (pos q.1) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        obtain ⟨h1, _⟩ := mem_bits.1 hp
        exact ⟨by omega, M.row p h1 x⟩
      obtain ⟨h1, h2⟩ := zeroSet_spec x (fun p => M.val x (pos p)) _ _ z hin' hz
      have hrow : ∀ j ∈ w.toSet, ∃ q ∈ (bits rows.size w).map (fun p => (p, rows.getD p default)),
          q.1 = j.val := fun j hj =>
        ⟨_, List.mem_map.2 ⟨j.val, mem_bits.2 ⟨hw _ j.isLt (mem_toSet.1 hj), mem_toSet.1 hj⟩, rfl⟩, rfl⟩
      have hzero : zset w.toSet (M.val x) = z.toSet := by
        ext j
        rw [mem_zset, mem_toSet (m := z), h2 _ j.isLt, has_empty, pos_eq]
        constructor
        · exact fun ⟨a, b⟩ => Or.inr ⟨hrow j a, b⟩
        · rintro (h | ⟨⟨q, hq, e⟩, b⟩)
          · exact absurd h (by decide)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
            exact ⟨mem_toSet.2 (e ▸ (mem_bits.1 hp).2), b⟩
      have hx : IsItem M w (z, x) := by
        refine ⟨hx37, M.mem _, fun j hj => ?_, ?_, hzero⟩
        · obtain ⟨q, hq, e⟩ := hrow j hj
          have := h1 q hq
          simp only [e, pos_eq] at this
          exact this
        · by_contra hn
          push Not at hn
          refine hzw (toSet_inj ?_)
          rw [← hzero]
          ext j
          rw [mem_zset]
          exact ⟨And.left, fun h => ⟨h, hn j h⟩⟩
      have hempty : Inv M w d G (St.empty rows.size) := by
        refine ⟨fun m hm => ?_, by simp [St.empty], fun k q hq => ?_, fun c hc => ?_, fun c hc => ?_⟩
        · simp [St.empty] at hm
        · change q ∈ (Array.replicate 256 []).getD k [] at hq
          by_cases hk : k < 256
          · rw [getD_lt _ _ (by simpa using hk)] at hq; simp at hq
          · rw [getD_ge _ _ (by simpa using hk)] at hq; simp at hq
        · simp [St.empty] at hc
        · simp [St.empty] at hc
      refine run_spec (d := d) (G := G) ⟨rfl, rfl, rfl, rfl, h192, hw, hG, hd2, hin⟩ hd (ih _) _ _ _ f' ans
        ?_ h
      refine (note_spec (G := G) (d := d) (y := fun _ => x) ?_ hG hempty hx).1
      rfl

end NineSites.Topo
