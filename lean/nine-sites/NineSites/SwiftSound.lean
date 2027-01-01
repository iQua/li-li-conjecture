import NineSites.WallSound
import NineSites.TraverseSound

set_option autoImplicit false

/-! # Soundness of the quicker traversal -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Sep

variable {E : Submodule ℝ (Fin 192 → ℝ)} {rows : Array Row}
variable {M : Model E rows pos} {w : Mask} {d : ℕ} {G : List Sym}

/-! ### The neighbor in one direction -/

/-- The values of `x` on the rows of `w` where they are positive. -/
structure Vals (M : Model E rows pos) (w : Mask) (x : Array Int) (l : List (Int × ℕ × Row)) : Prop where
  mem : ∀ q ∈ l, 0 < q.1 ∧ (q.1 : ℝ) = M.val x (pos q.2.1) ∧ q.2.1 < 192 ∧
    ∀ t, ((ev t q.2.2 : ℤ) : ℝ) = M.val t (pos q.2.1)
  all : ∀ q < 192, w.has q = true ∧ 0 < M.val x (pos q) ↔ ∃ u ∈ l, u.2.1 = q

theorem ratio_cand {z : Mask} {x : Array Int} (hx : IsItem M w (z, x)) {v : ℤ} {p : ℕ} {r : Row}
    {xs : List (Int × ℕ × Row)} (hv : Vals M w x ((v, p, r) :: xs)) {y : Mask} {t : Array Int}
    (hit : IsItem M z (y, t)) {a c : ℤ} {m : Mask}
    (hr : ratio t xs (ev t r) v ((⟨0, 0, 0⟩ : Mask).set p) = (a, c, m)) :
    Cand E w.toSet (y.join m).toSet (fun j => c * M.val t j - a * M.val x j) ∧ (0 : ℝ) < c ∧
      ∃ k ∈ w.toSet, M.val x k ≠ 0 ∧ c * M.val t k - a * M.val x k = 0 := by
  obtain ⟨hxs, hall⟩ := hv
  obtain ⟨ht37, ht⟩ := hit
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
  rw [hr] at hleast
  simp only at hleast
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
  obtain ⟨q, hq, h0⟩ := hleast.some
  have hq192 : q < 192 := by
    rcases hq with rfl | ⟨u, hu, rfl⟩
    · exact p192
    · exact (hxs u (List.mem_cons_of_mem _ hu)).2.2.1
  obtain ⟨q1, q2⟩ := (hQ q hq192).1 hq
  exact ⟨hcand, hc, pos q, (mem_mask hq192).2 q1, q2.ne', h0⟩

/-- A recorded neighbor is right. -/
def Nb.Ok (M : Model E rows pos) (w : Mask) (G : List Sym) (x : Array Int) (n : Nb) : Prop :=
  IsItem M w (n.z, join (-n.s) n.t n.x x) ∧ Sim (gens G) n.z.toSet n.c.toSet

/-- The parameters fit together. -/
structure Plan.Fits (e : Plan) (M : Model E rows pos) (w : Mask) (d : ℕ) (G : List Sym) : Prop where
  rowsEq : e.rows = rows
  wsEq : e.ws = (bits rows.size w).map fun p => (p, rows.getD p default)
  dEq : e.d = d
  GEq : e.G = G
  size : rows.size ≤ 192
  sub : InRows rows w
  auts : Auts E w G
  two : 2 ≤ d
  inside : ∃ x0 ∈ E, ∀ j ∈ w.toSet, 0 < x0 j
  small : ∀ p ∈ w.toSet, p.val < 128
  chainEq : ∀ ps ∈ e.chain, ∀ p ∈ ps, ∃ g ∈ G, p.to = Turn.make g
  turnsEq : e.turns = G.map Turn.make
  groupEq : e.group = true → ∀ γ ∈ gens G, ∀ δ ∈ gens G, ∃ ε ∈ gens G, ∀ Z ⊆ w.toSet, img ε Z = img γ (img δ Z)

theorem settle_sim {c : List (List Probe)} (hG : Auts E w G) (h128 : ∀ p ∈ w.toSet, p.val < 128)
    (hc : ∀ ps ∈ c, ∀ p ∈ ps, ∃ g ∈ G, p.to = Turn.make g) {z : Mask} (hz : z.toSet ⊆ w.toSet) :
    Sim (gens G) z.toSet (settle z c [z]).1.toSet := by
  refine (settle_spec z (fun y => y.toSet ⊆ w.toSet ∧ Sim (gens G) z.toSet y.toSet) ⟨hz, Sim.refl _⟩ c [z]
    ?_ ?_).2
  · intro ps hps p hp y ⟨h1, h2⟩
    obtain ⟨g, hg, e⟩ := hc ps hps p hp
    obtain ⟨⟨γ, hr, _⟩, hw⟩ := hG g hg
    have h3 : img γ y.toSet ⊆ w.toSet := by
      have : img γ w.toSet = w.toSet := by rw [← hr, hw]
      rw [← this]; exact map_subset_map.2 h1
    have h4 := turn_act hr (fun q hq => h128 q (h1 hq)) fun q hq => h128 q (h3 hq)
    rw [e, h4]
    exact ⟨h3, h2.trans (Sim.of_mem (show γ ∈ gens G from ⟨g, hg, hr⟩) _)⟩
  · intro y hy
    rw [List.mem_singleton.1 hy]; exact ⟨hz, Sim.refl _⟩

theorem around_spec {e : Plan} (he : e.Fits M w d G) {z : Mask} {x : Array Int} (hx : IsItem M w (z, x))
    {v : ℤ} {p : ℕ} {r : Row} {xs : List (Int × ℕ × Row)} (hv : Vals M w x ((v, p, r) :: xs)) :
    ∀ (l : List Item) (acc : List Nb), (∀ it ∈ l, IsItem M z it) → (∀ n ∈ acc, n.Ok M w G x) →
      (∀ n ∈ e.around x v p r xs l acc, n.Ok M w G x) ∧ (∀ n ∈ acc, n ∈ e.around x v p r xs l acc) ∧
      ∀ it ∈ l, ∀ P : Set (Finset (Fin 192)), (∀ n ∈ e.around x v p r xs l acc, ∃ A ∈ P, Sim (gens G) A n.c.toSet) →
        Near w.toSet (gens G) P (M.val x) (M.val it.2)
  | [], acc, _, h => ⟨h, fun _ h => h, by simp⟩
  | (y, t) :: l, acc, hl, hacc => by
    have hit := hl _ List.mem_cons_self
    unfold Plan.around
    generalize hr : ratio t xs (ev t r) v ((⟨0, 0, 0⟩ : Mask).set p) = acm
    obtain ⟨a, c, m⟩ := acm
    obtain ⟨h1, h2, k, hk, h3, h4⟩ := ratio_cand hx hv hit hr
    have hsim := settle_sim (z := y.join m) he.auts he.small he.chainEq h1.sub
    dsimp only
    generalize settle (y.join m) e.chain [y.join m] = nk at hsim
    obtain ⟨n, k'⟩ := nk
    dsimp only at hsim ⊢
    have hnew : Nb.Ok M w G x ⟨n, k', y.join m, a, c, t⟩ := ⟨join_item hx.1 hit.1 h1, hsim⟩
    obtain ⟨i1, i2, i3⟩ := around_spec he hx hv l (⟨n, k', y.join m, a, c, t⟩ :: acc)
      (fun it h => hl it (List.mem_cons_of_mem _ h)) (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hnew
        · exact hacc q hq)
    refine ⟨i1, fun q hq => i2 q (List.mem_cons_of_mem _ hq), fun it hit' P hP => ?_⟩
    rcases List.mem_cons.1 hit' with rfl | hit'
    · obtain ⟨A, hA, h5⟩ := hP _ (i2 _ List.mem_cons_self)
      exact ⟨a, c, h2, h1.nonneg, ⟨k, hk, h3, h4⟩, A, hA, by rw [h1.zero]; exact h5.trans hsim.symm⟩
    · exact i3 it hit' P hP

/-- The list of neighbors of one ray is complete. -/
structure Full (M : Model E rows pos) (w : Mask) (d : ℕ) (G : List Sym) (it : Item) (l : List Nb) : Prop where
  ok : ∀ n ∈ l, n.Ok M w G it.2
  dim : Cone.dim E w.toSet = d
  ray : ∃ y, Cone.Ray E w.toSet y ∧ zset w.toSet y = it.1.toSet
  seen : ∀ P : Set (Finset (Fin 192)), (∀ n ∈ l, ∃ A ∈ P, Sim (gens G) A n.c.toSet) →
    Seen E w.toSet (gens G) P it.1.toSet

theorem expand_spec {e : Plan} (he : e.Fits M w d G) {it : Item} (hx : IsItem M w it) {G' : List Sym}
    (hG' : Auts E it.1 G') (hGG : gens G' ⊆ gens G) {l : List Item} (hl : Sound M it.1 (d - 1) G' l)
    (hd : Cone.dim E w.toSet ≤ d) {ns : List Nb} (h : e.expand it.2 l = some ns) : Full M w d G it ns := by
  obtain ⟨z, x⟩ := it
  dsimp only at hx hG' hl h ⊢
  have hxc : Cand E w.toSet z.toSet (M.val x) := hx.2
  obtain ⟨hdz, hdr⟩ := hxc.dim
  have h1 : Cone.dim E z.toSet = d - 1 := hl.dim
  have h2 := he.two
  have hdw : Cone.dim E w.toSet = d := by omega
  have hray : Cone.Ray E w.toSet (M.val x) := hdr (by omega)
  unfold Plan.expand at h
  split at h
  swap
  · simp at h
  rename_i v p r xs hxs
  rw [Option.some.injEq] at h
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
  have hv : Vals M w x ((v, p, r) :: xs) := by
    have hxs' : ∀ q ∈ (v, p, r) :: xs, 0 < q.1 ∧ (q.1 : ℝ) = M.val x (pos q.2.1) ∧ q.2.1 < 192 ∧
        ∀ t, ((ev t q.2.2 : ℤ) : ℝ) = M.val t (pos q.2.1) := by
      intro q hq
      obtain ⟨⟨h1, _⟩, h2, h3, h4⟩ := (hmem q).1 hq
      have h5 : ∀ t, ((ev t q.2.2 : ℤ) : ℝ) = M.val t (pos q.2.1) := fun t => by
        rw [h2]; exact M.row _ h1 t
      exact ⟨h4 ▸ h3, by rw [h4]; exact h5 x, lt_of_lt_of_le h1 he.size, h5⟩
    refine ⟨hxs', fun q hq => ⟨?_, ?_⟩⟩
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
  obtain ⟨a1, -, a3⟩ := around_spec he hx hv l [] hl.item (by simp)
  rw [h] at a1 a3
  exact ⟨a1, hdw, ⟨_, hray, hxc.zero⟩, fun P hP =>
    seen_of_near he.auts.gens hray hxc.zero hG' hGG hl fun it hit => a3 it hit P hP⟩

/-! ### Several rays -/

theorem look_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) (lim : ℕ) : ∀ (l : List Entry)
    (f : Frame) (acc : List Found), (∀ q ∈ l, IsItem M w q.1) → ∀ u ∈ (e.look lim l f acc).1,
      u ∈ acc ∨ u.1 ∈ l ∧ ∀ ns, u.2 = some ns → Full M w d G u.1.1 ns
  | [], f, acc, _, u, hu => Or.inl hu
  | it :: l, f, acc, hl, u, hu => by
    unfold Plan.look at hu
    generalize hs : solve e.rows it.1.1 (e.d - 1) lim f = sol at hu
    obtain ⟨a, f1⟩ := sol
    dsimp only at hu
    rcases look_spec he hd lim l f1 _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) u hu with h | ⟨h1, h2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · refine Or.inr ⟨List.mem_cons_self, fun ns hns => ?_⟩
        dsimp only at hns
        obtain ⟨ans, rfl, h3⟩ := Option.bind_eq_some_iff.1 hns
        have hx := hl _ List.mem_cons_self
        have hz : InRows rows it.1.1 := fun p hp h1 =>
          he.sub p hp ((mem_mask hp).1 (hx.2.sub ((mem_mask hp).2 h1)))
        have hdz := hx.2.dim
        rw [he.rowsEq, he.dEq] at hs
        exact expand_spec he hx (G' := []) (fun g hg => by simp at hg) (by rintro γ ⟨g, hg, _⟩; simp at hg)
          (solve_sound M he.size hz (by omega) [] hs) hd h3
      · exact Or.inl h
    · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem mem_chunks {α : Type} (n : ℕ) : ∀ (fuel : ℕ) (l : List α), ∀ c ∈ chunks n fuel l, ∀ a ∈ c, a ∈ l
  | 0, l, c, hc, a, ha => by simp [chunks] at hc
  | fuel + 1, l, c, hc, a, ha => by
    unfold chunks at hc
    split_ifs at hc
    · simp at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_of_mem_take ha
    · exact List.mem_of_mem_drop (mem_chunks n fuel _ c hc a ha)

theorem lookAll_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) (lim n : ℕ) {l : List Entry}
    {f : Frame} (hl : ∀ q ∈ l, IsItem M w q.1) : ∀ u ∈ (e.lookAll lim n l f).1,
      u.1 ∈ l ∧ ∀ ns, u.2 = some ns → Full M w d G u.1.1 ns := by
  intro u hu
  unfold Plan.lookAll at hu
  dsimp only at hu
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 hu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  have hc' := mem_chunks _ _ _ c hc
  change u ∈ (e.look lim c f []).1 at h
  rcases look_spec he hd lim c f [] (fun q hq => hl q (hc' q hq)) u h with h | ⟨h1, h2⟩
  · simp at h
  · exact ⟨hc' _ h1, h2⟩

/-! ### The state -/

/-- What is known about a state. -/
structure WalkOk (M : Model E rows pos) (w : Mask) (d : ℕ) (G : List Sym) (s : Walk) : Prop where
  known : ∀ m, s.known.contains m = true → ∃ A ∈ recs s.reps, Sim (gens G) A m.toSet
  reps : ∀ r ∈ s.reps, IsItem M w r
  easy : ∀ k, ∀ q ∈ s.easy.getD k [], q.1 ∈ s.reps
  hard : ∀ q ∈ s.hard, q.1 ∈ s.reps
  must : ∀ q ∈ s.must, q.1 ∈ s.reps
  done : ∀ c, s.done.contains c = true → (∃ r ∈ s.reps, r.1 = c) ∧
    Seen E w.toSet (gens G) (recs s.reps) c.toSet ∧ (∃ y, Cone.Ray E w.toSet y ∧ zset w.toSet y = c.toSet) ∧
    Cone.dim E w.toSet = d
  aside : ∀ c, s.aside.contains c = true → Two c.a c.b ∈ s.wall.cells.fam
  wall : Wall G w (d - 2) s.wall.cells
  wallReps : ∀ Z ∈ s.wall.cells.fam, ∃ A ∈ recs s.reps, Sim (gens G) A Z

/-- What a step may do to a state. -/
structure More (s s' : Walk) : Prop where
  reps : ∀ r ∈ s.reps, r ∈ s'.reps
  hard : s'.hard = s.hard
  must : s'.must = s.must

theorem More.refl (s : Walk) : More s s := ⟨fun _ h => h, rfl, rfl⟩

theorem More.trans {s s' s'' : Walk} (h : More s s') (h' : More s' s'') : More s s'' :=
  ⟨fun r hr => h'.reps r (h.reps r hr), h'.hard.trans h.hard, h'.must.trans h.must⟩

theorem record_spec (e : Plan) (x : Array Int) : ∀ (l : List Nb) (s : Walk), WalkOk M w d G s →
    (∀ n ∈ l, n.Ok M w G x) → WalkOk M w d G (e.record x l s) ∧ More s (e.record x l s) ∧
      ∀ n ∈ l, ∃ A ∈ recs (e.record x l s).reps, Sim (gens G) A n.c.toSet
  | [], s, hs, _ => ⟨hs, More.refl s, by simp⟩
  | ⟨c, k, z, a, b, t⟩ :: l, s, hs, hl => by
    have hl' : ∀ n ∈ l, n.Ok M w G x := fun n hn => hl n (List.mem_cons_of_mem _ hn)
    obtain ⟨hi, hsim⟩ := hl _ List.mem_cons_self
    dsimp only at hi hsim
    unfold Plan.record
    split_ifs with hk
    · obtain ⟨i1, i2, i3⟩ := record_spec e x l s hs hl'
      refine ⟨i1, i2, fun n hn => ?_⟩
      rcases List.mem_cons.1 hn with rfl | hn
      · obtain ⟨A, hA, h⟩ := hs.known c hk
        exact ⟨A, recs_mono i2.reps hA, h⟩
      · exact i3 n hn
    · obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
      dsimp only
      generalize join (-a) b t x = y at hi
      have hsub : ∀ r ∈ reps, r ∈ (z, y) :: reps := fun r hr => List.mem_cons_of_mem _ hr
      obtain ⟨i1, i2, i3⟩ := record_spec e x l ⟨known.insert c, (z, y) :: reps, done,
        easy.modify (min 127 (z.count - (e.d - 1))) (((z, y), e.order / max k 1) :: ·), hard, must,
        pending + e.order / max k 1, bump true e.rows.size (e.closure z) cover, aside, wall⟩ (by
          refine ⟨fun m hm => ?_, fun r hr => ?_, fun k q hq => ?_, fun q hq => hsub _ (hs.hard q hq),
            fun q hq => hsub _ (hs.must q hq), fun c hc => ?_, hs.aside, hs.wall, fun Z hZ => ?_⟩
          · dsimp only at hm
            rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hm
            rcases hm with rfl | hm
            · exact ⟨_, ⟨(z, y), List.mem_cons_self, rfl⟩, hsim⟩
            · obtain ⟨A, hA, h⟩ := hs.known m hm
              exact ⟨A, recs_mono hsub hA, h⟩
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact hi
            · exact hs.reps r hr
          · dsimp only at hq
            rw [getD_modify] at hq
            split_ifs at hq
            · rcases List.mem_cons.1 hq with rfl | hq
              · exact List.mem_cons_self
              · exact hsub _ (hs.easy k q hq)
            · exact hsub _ (hs.easy k q hq)
          · obtain ⟨⟨r, hr, h1⟩, h2, h3⟩ := hs.done c hc
            exact ⟨⟨r, hsub r hr, h1⟩, h2.mono (recs_mono hsub), h3⟩
          · obtain ⟨A, hA, h⟩ := hs.wallReps Z hZ
            exact ⟨A, recs_mono hsub hA, h⟩) hl'
      refine ⟨i1, ⟨fun r hr => i2.reps r (hsub r hr), i2.hard, i2.must⟩, fun n hn => ?_⟩
      rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨_, ⟨(z, y), i2.reps _ List.mem_cons_self, rfl⟩, hsim⟩
      · exact i3 n hn

theorem finish_spec (e : Plan) {it : Entry} {l : List Nb} {s : Walk} (hs : WalkOk M w d G s)
    (hit : it.1 ∈ s.reps) (hf : Full M w d G it.1 l) :
    WalkOk M w d G (e.finish it l s) ∧ More s (e.finish it l s) := by
  obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
  obtain ⟨i1, i2, i3⟩ := record_spec e it.1.2 l
    ⟨known, reps, done, easy, hard, must, pending - it.2, bump false e.rows.size (e.closure it.1.1) cover, aside, wall⟩
    ⟨hs.known, hs.reps, hs.easy, hs.hard, hs.must, hs.done, hs.aside, hs.wall, hs.wallReps⟩ hf.ok
  unfold Plan.finish
  dsimp only
  generalize e.record it.1.2 l
    ⟨known, reps, done, easy, hard, must, pending - it.2, bump false e.rows.size (e.closure it.1.1) cover, aside, wall⟩ = s' at i1 i2 i3
  refine ⟨⟨i1.known, i1.reps, i1.easy, i1.hard, i1.must, fun c hc => ?_, i1.aside, i1.wall, i1.wallReps⟩,
    ⟨i2.reps, i2.hard, i2.must⟩⟩
  dsimp only at hc
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | hc
  · exact ⟨⟨_, i2.reps _ hit, rfl⟩, hf.seen _ i3, hf.ray, hf.dim⟩
  · exact i1.done c hc

theorem absorb_spec (e : Plan) : ∀ (l : List Found) (s : Walk), WalkOk M w d G s →
    (∀ u ∈ l, u.1.1 ∈ s.reps ∧ ∀ ns, u.2 = some ns → Full M w d G u.1.1 ns) → WalkOk M w d G (e.absorb l s)
  | [], s, hs, _ => hs
  | (it, some ns) :: l, s, hs, hl => by
    obtain ⟨h1, h2⟩ := hl _ List.mem_cons_self
    obtain ⟨i1, i2⟩ := finish_spec e hs h1 (h2 ns rfl)
    exact absorb_spec e l _ i1 fun u hu =>
      ⟨i2.reps _ (hl u (List.mem_cons_of_mem _ hu)).1, (hl u (List.mem_cons_of_mem _ hu)).2⟩
  | (it, none) :: l, s, hs, hl => by
    obtain ⟨h1, -⟩ := hl _ List.mem_cons_self
    obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    refine absorb_spec e l _ ⟨hs.known, hs.reps, hs.easy, fun q hq => ?_, hs.must, hs.done, hs.aside, hs.wall,
      hs.wallReps⟩ fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1
    · exact hs.hard q hq

/-! ### Rays put aside -/

/-- One more ray is put aside. -/
theorem aside_spec {e : Plan} (he : e.Fits M w d G) (hgr : e.group = true) (hd : 4 ≤ d) {it : Entry} {s : Walk}
    (hs : WalkOk M w d G s) (hit : it.1 ∈ s.reps) (ht : e.idle s.wall it = true) :
    WalkOk M w d G ⟨s.known, s.reps, s.done, s.easy, s.hard, s.must, s.pending, s.cover, s.aside.insert it.1.1,
      (Cells.addAll (imagesOf it.1.1 e.turns {} []).2 .nil).shelve s.wall⟩ := by
  obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
  change e.test wall it.1.1 (imagesOf it.1.1 e.turns {} []).1 (imagesOf it.1.1 e.turns {} []).2 = true at ht
  have hz := (hs.reps _ hit).2.sub
  obtain ⟨t1, t2, t3⟩ := test_spec (k := d - 4) (by rw [he.dEq]; omega) he.turnsEq he.small
    (fun g hg => by
      obtain ⟨⟨γ, h1, _⟩, h2⟩ := he.auts g hg
      exact ⟨γ, h1, h2⟩) (he.groupEq hgr) (by rw [show d - 4 + 2 = d - 2 by omega]; exact hs.wall) hz ht
  rw [show d - 4 + 2 = d - 2 by omega] at t1
  refine ⟨hs.known, hs.reps, hs.easy, hs.hard, hs.must, hs.done, fun c hc => ?_, t1, fun Z hZ => ?_⟩
  · dsimp only at hc ⊢
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc
    · exact t2
    · exact (Cells.shelve_spec _ _ _).2 (Or.inr (hs.aside c hc))
  · rcases t3 Z hZ with h | h
    · exact hs.wallReps Z h
    · exact ⟨_, ⟨_, hit, rfl⟩, h⟩

theorem accept_spec {e : Plan} (he : e.Fits M w d G) (hgr : e.group = true) (hd : 4 ≤ d) : ∀ (l : List Entry)
    (s : Walk), WalkOk M w d G s → (∀ q ∈ l, q.1 ∈ s.reps) → WalkOk M w d G (accept (e.tests l s.wall) s).2 ∧
      (accept (e.tests l s.wall) s).2.reps = s.reps ∧ ∀ q ∈ (accept (e.tests l s.wall) s).1, q ∈ l
  | [], s, hs, _ => ⟨hs, rfl, by simp [Plan.tests, accept]⟩
  | it :: l, s, hs, hl => by
    have hl' : ∀ q ∈ l, q.1 ∈ s.reps := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hit := hl _ List.mem_cons_self
    obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    unfold Plan.tests accept
    dsimp only
    split_ifs with ht
    · obtain ⟨i1, i2, i3⟩ := accept_spec he hgr hd l _ (aside_spec he hgr hd hs hit ht) hl'
      exact ⟨i1, i2, fun q hq => List.mem_cons_of_mem _ (i3 q hq)⟩
    · refine ⟨⟨hs.known, hs.reps, hs.easy, hs.hard, fun q hq => ?_, hs.done, hs.aside, hs.wall, hs.wallReps⟩, rfl,
        fun q hq => ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hit
        · exact hs.must q hq
      · have key : ∀ (l : List Entry) (c : Shelf), (e.tests l c).map (·.1) = l := by
          intro l
          induction l with
          | nil => exact fun _ => rfl
          | cons a l ih => exact fun c => by unfold Plan.tests; dsimp only; rw [List.map_cons, ih]
        change q ∈ (e.tests l _).map (·.1) at hq
        rw [key] at hq
        exact List.mem_cons_of_mem _ hq

theorem pick_spec {e : Plan} (he : e.Fits M w d G) (hgr : e.group = true) (hd : 4 ≤ d) (l : List Entry)
    (s : Walk) (hs : WalkOk M w d G s) (hl : ∀ q ∈ l, q.1 ∈ s.reps) : WalkOk M w d G (e.pick l s).2 ∧
      (e.pick l s).2.reps = s.reps ∧ ∀ q ∈ (e.pick l s).1, q ∈ l := by
  obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
  unfold Plan.pick
  dsimp only
  have hgood : ∀ q ∈ ((l.map fun it => (it, Task.spawn fun _ => e.idle wall it)).filter fun t => t.2.get).map (·.1),
      q ∈ l ∧ e.idle wall q = true := fun q hq => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    obtain ⟨it, h3, rfl⟩ := List.mem_map.1 h1
    exact ⟨h3, h2⟩
  have hbad : ∀ q ∈ ((l.map fun it => (it, Task.spawn fun _ => e.idle wall it)).filter fun t => !t.2.get).map (·.1),
      q ∈ l := fun q hq => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    obtain ⟨it, h3, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ht).1
    exact h3
  generalize ((l.map fun it => (it, Task.spawn fun _ => e.idle wall it)).filter fun t => t.2.get).map (·.1) = good at hgood
  generalize ((l.map fun it => (it, Task.spawn fun _ => e.idle wall it)).filter fun t => !t.2.get).map (·.1) = bad at hbad
  have hs' : WalkOk M w d G ⟨known, reps, done, easy, hard, bad ++ must, pending, cover, aside, wall⟩ := by
    refine ⟨hs.known, hs.reps, hs.easy, hs.hard, fun q hq => ?_, hs.done, hs.aside, hs.wall, hs.wallReps⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hl q (hbad q hq)
    · exact hs.must q hq
  cases good with
  | nil => exact ⟨hs', rfl, fun q hq => absurd hq List.not_mem_nil⟩
  | cons it r =>
    obtain ⟨h1, h2⟩ := hgood it List.mem_cons_self
    exact ⟨aside_spec he hgr hd hs' (hl it h1) h2, rfl, fun q hq => (hgood q (List.mem_cons_of_mem _ hq)).1⟩

theorem sift_spec {e : Plan} (he : e.Fits M w d G) (hgr : e.group = true) (hd : 4 ≤ d) (one : Bool) :
    ∀ (fuel : ℕ) (l : List Entry) (s : Walk), WalkOk M w d G s → (∀ q ∈ l, q.1 ∈ s.reps) →
      WalkOk M w d G (e.sift one fuel l s)
  | 0, l, s, hs, hl => by
    obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    refine ⟨hs.known, hs.reps, hs.easy, hs.hard, fun q hq => ?_, hs.done, hs.aside, hs.wall, hs.wallReps⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hl q hq
    · exact hs.must q hq
  | fuel + 1, l, s, hs, hl => by
    unfold Plan.sift
    split_ifs with h0 h1
    · exact hs
    all_goals
      have hl' : ∀ q ∈ l.take 12, q.1 ∈ s.reps := fun q hq => hl q (List.mem_of_mem_take hq)
    · obtain ⟨i1, i2, i3⟩ := pick_spec he hgr hd (l.take 12) s hs hl'
      generalize e.pick (l.take 12) s = rs at i1 i2 i3
      obtain ⟨r, s'⟩ := rs
      refine sift_spec he hgr hd one fuel _ s' i1 fun q hq => ?_
      rw [i2]
      rcases List.mem_append.1 hq with hq | hq
      · exact hl' q (i3 q hq)
      · exact hl q (List.mem_of_mem_drop hq)
    · obtain ⟨i1, i2, i3⟩ := accept_spec he hgr hd (l.take 12) s hs hl'
      generalize accept (e.tests (l.take 12) s.wall) s = rs at i1 i2 i3
      obtain ⟨r, s'⟩ := rs
      refine sift_spec he hgr hd one fuel _ s' i1 fun q hq => ?_
      rw [i2]
      rcases List.mem_append.1 hq with hq | hq
      · exact hl' q (i3 q hq)
      · exact hl q (List.mem_of_mem_drop hq)

theorem mem_bySize {up : Bool} {l : List Entry} {q : Entry} : q ∈ bySize up l ↔ q ∈ l := List.mem_mergeSort

theorem sweep_spec {e : Plan} (he : e.Fits M w d G) (hgr : e.group = true) (hd : 4 ≤ d) : ∀ (one : Bool)
    (fuel : ℕ) (l : List Entry) (s : Walk), WalkOk M w d G s → (∀ q ∈ l, q.1 ∈ s.reps) →
      WalkOk M w d G (e.sweep one fuel l s)
  | one, 0, l, s, hs, hl => by
    obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    refine ⟨hs.known, hs.reps, hs.easy, hs.hard, fun q hq => ?_, hs.done, hs.aside, hs.wall, hs.wallReps⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hl q hq
    · exact hs.must q hq
  | one, fuel + 1, l, s, hs, hl => by
    have h1 := sift_spec he hgr hd one (l.length + 1) (bySize false l) s hs fun q hq => hl q (mem_bySize.1 hq)
    unfold Plan.sweep
    generalize e.sift one (l.length + 1) (bySize false l) s = s' at h1
    obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s'
    dsimp only
    split_ifs
    · exact ⟨h1.known, h1.reps, h1.easy, h1.hard, fun q hq => h1.must q (mem_bySize.1 hq), h1.done, h1.aside,
        h1.wall, h1.wallReps⟩
    · exact sweep_spec he hgr hd true fuel must ⟨known, reps, done, easy, hard, [], pending, cover, aside, wall⟩
        ⟨h1.known, h1.reps, h1.easy, h1.hard, fun q hq => absurd hq List.not_mem_nil, h1.done, h1.aside, h1.wall,
          h1.wallReps⟩ h1.must

/-! ### The end of the walk -/

theorem holds_spec {x y : UInt64} : ∀ {l : Cells}, l.holds x y = true ↔ Two x y ∈ l.fam
  | .nil => by simp [Cells.holds, Cells.fam]
  | .cons a b l => by
    unfold Cells.holds
    rw [Bool.or_eq_true, holds_spec, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    simp only [Cells.fam, List.mem_cons]
    refine or_congr_left ⟨?_, fun h => ?_⟩
    · rintro ⟨rfl, rfl⟩; rfl
    · have := toSet_inj (m := ⟨x, y, 0⟩) (n := ⟨a, b, 0⟩) h
      rw [Mask.mk.injEq] at this
      exact ⟨this.1.symm, this.2.1.symm⟩

theorem shelf_holds_spec {x y : UInt64} : ∀ {l : Shelf}, l.holds x y = true ↔ Two x y ∈ l.cells.fam
  | .nil => by simp [Shelf.holds, Shelf.cells, Cells.fam]
  | .one a b l => by
    have h := holds_spec (x := x) (y := y) (l := .cons a b .nil)
    unfold Shelf.holds
    simp only [Cells.holds, Bool.or_false, Cells.fam, List.mem_singleton] at h
    rw [Bool.or_eq_true, h, shelf_holds_spec]
    simp only [Shelf.cells, Cells.fam, List.mem_cons]
  | .four a b c d e f g h l => by
    have key : ∀ a b : UInt64, (a == x && b == y) = true ↔ Two x y = Two a b := fun a b => by
      have h := holds_spec (x := x) (y := y) (l := .cons a b .nil)
      simpa only [Cells.holds, Bool.or_false, Cells.fam, List.mem_singleton] using h
    unfold Shelf.holds
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, key, key, key, key, shelf_holds_spec]
    simp only [Shelf.cells, Cells.fam, List.mem_cons]
    tauto

/-- The common end of the walk: a family without homology that contains the rays not visited. -/
theorem end_spec {e : Plan} (he : e.Fits M w d G) {s : Walk} (hs : WalkOk M w d G s) {l : Cells}
    (hl : Wall G w (d - 2) l) (hr : ∀ Z ∈ l.fam, ∃ A ∈ recs s.reps, Sim (gens G) A Z)
    (h1 : ∀ r ∈ s.reps, s.done.contains r.1 = true ∨ Two r.1.a r.1.b ∈ l.fam)
    (h2 : ∃ r ∈ s.reps, s.done.contains r.1 = true ∧ Two r.1.a r.1.b ∉ l.fam) : Sound M w d G s.reps := by
  obtain ⟨r0, hr0, hd0, hn0⟩ := h2
  have hdim := (hs.done _ hd0).2.2.2
  have htwo : ∀ r ∈ s.reps, Two r.1.a r.1.b = r.1.toSet := fun r hr =>
    two_of _ fun p hp => he.small p ((hs.reps r hr).2.sub hp)
  refine ⟨hdim, hs.reps, fun u hu => ?_⟩
  obtain ⟨x0, hx0, h0⟩ := he.inside
  have key := walk_complete (P := recs s.reps)
    (D := {Z | ∃ r ∈ s.reps, s.done.contains r.1 = true ∧ Z = r.1.toSet})
    (H := {Z | Z ∈ l.fam}) he.auts.gens hx0 h0 (by rw [hdim]; exact he.two) ?_ ?_ ?_ ?_ ?_
    hr hl.closed ?_ (by rw [hdim]; exact hl.vanishes) hu
  · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := key
    exact ⟨r, hr, h1⟩
  · rintro _ ⟨r, hr, rfl⟩; exact ⟨_, (hs.reps r hr).2⟩
  · rintro _ ⟨r, hr, _, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro _ ⟨r, hr, hd, rfl⟩; exact (hs.done _ hd).2.1
  · rintro _ ⟨r, hr, hd, rfl⟩; exact (hs.done _ hd).2.2.1
  · rintro _ ⟨r, hr, rfl⟩
    rcases h1 r hr with h | h
    · exact Or.inl ⟨r, hr, h, rfl⟩
    · exact Or.inr (by rw [← htwo r hr]; exact h)
  · exact ⟨_, ⟨r0, hr0, hd0, rfl⟩, by rw [← htwo r0 hr0]; exact hn0⟩

theorem closed_spec {e : Plan} (he : e.Fits M w d G) {s : Walk} (hs : WalkOk M w d G s) (h : s.closed = true) :
    Sound M w d G s.reps := by
  unfold Walk.closed at h
  rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨h1, r, hr, h2⟩ := h
  refine end_spec he hs hs.wall hs.wallReps (fun r hr => ?_) ⟨r, hr, ?_⟩
  · have := h1 r hr
    rw [Bool.or_eq_true] at this
    exact this.imp_right (hs.aside _)
  · rw [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact ⟨h2.1, fun h3 => by rw [shelf_holds_spec.2 h3] at h2; exact absurd h2.2 (by decide)⟩

theorem images_spec {e : Plan} (he : e.Fits M w d G) (hgr : e.group = true) {z : Mask} (hz : z.toSet ⊆ w.toSet) :
    (∀ q ∈ (imagesOf z e.turns {} []).2, Two q.1.a q.1.b ⊆ w.toSet ∧ Sim (gens G) z.toSet (Two q.1.a q.1.b)) ∧
      ∀ γ ∈ gens G, ∀ q ∈ (imagesOf z e.turns {} []).2, ∃ q' ∈ (imagesOf z e.turns {} []).2,
        Two q'.1.a q'.1.b = img γ (Two q.1.a q.1.b) := by
  obtain ⟨i1, -, i3⟩ := imagesOf_spec z e.turns {} []
  have i3 := i3 (fun m hm => by simp at hm)
  generalize (imagesOf z e.turns {} []).2 = ims at i1 i3 ⊢
  have himg : ∀ γ ∈ gens G, ∀ Z ⊆ w.toSet, img γ Z ⊆ w.toSet := fun γ hγ Z hZ => by
    rw [← he.auts.gens.fix γ hγ]; exact map_subset_map.2 hZ
  have hact : ∀ g ∈ G, ∀ γ, Rep g γ → ((Turn.make g).act z).toSet = img γ z.toSet := fun g hg γ h1 =>
    turn_act h1 (fun p hp => he.small p (hz hp)) fun p hp => he.small p (himg γ ⟨g, hg, h1⟩ _ hz hp)
  have j1 : ∀ q ∈ ims, ∃ γ ∈ gens G, Two q.1.a q.1.b = img γ z.toSet := by
    intro q hq
    rcases i1 q hq with h1 | ⟨t, ht, rfl⟩
    · simp at h1
    rw [he.turnsEq] at ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ht
    obtain ⟨⟨γ, h1, _⟩, _⟩ := he.auts g hg
    have h2 := hact g hg γ h1
    refine ⟨γ, ⟨g, hg, h1⟩, ?_⟩
    rw [← h2]
    exact two_of _ fun p hp => he.small p (himg γ ⟨g, hg, h1⟩ _ hz (h2 ▸ hp))
  refine ⟨fun q hq => ?_, fun γ hγ q hq => ?_⟩
  · obtain ⟨γ, hγ, e1⟩ := j1 q hq
    rw [e1]; exact ⟨himg γ hγ _ hz, Sim.of_mem hγ _⟩
  · obtain ⟨δ, hδ, e1⟩ := j1 q hq
    obtain ⟨ε, ⟨g, hg, h1⟩, e2⟩ := he.groupEq hgr γ hγ δ hδ
    obtain ⟨q', hq', e3⟩ := i3 (Turn.make g) (by rw [he.turnsEq]; exact List.mem_map_of_mem hg)
    refine ⟨q', hq', ?_⟩
    have h2 := hact g hg ε h1
    rw [e1, ← e2 _ hz, ← h2, e3]
    exact two_of _ fun p hp => he.small p (himg ε ⟨g, hg, h1⟩ _ hz (h2 ▸ hp))

theorem left_spec (e : Plan) (s : Walk) : ∀ (rs : List Item) (l : Cells) (Z : Finset (Fin 192)),
    Z ∈ (e.left s rs l).fam ↔ Z ∈ l.fam ∨ ∃ r ∈ rs, ¬ s.done.contains r.1 = true ∧
      ∃ q ∈ (imagesOf r.1 e.turns {} []).2, Z = Two q.1.a q.1.b
  | [], l, Z => by simp [Plan.left]
  | r :: rs, l, Z => by
    unfold Plan.left
    rw [left_spec e s rs]
    simp only [List.mem_cons, exists_eq_or_imp]
    split_ifs with h
    · simp [h]
    · rw [addAll_spec]
      rw [and_iff_right h, or_assoc]

theorem quit_spec {e : Plan} (he : e.Fits M w d G) {s : Walk} (hs : WalkOk M w d G s) (h : e.quit s = true) :
    Sound M w d G s.reps := by
  unfold Plan.quit at h
  dsimp only at h
  have hL := left_spec e s s.reps .nil
  generalize e.left s s.reps .nil = l at h hL
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨hgr, hv⟩, h1⟩, r, hr, h2⟩ := h
  have hL' : ∀ Z ∈ l.fam, ∃ r ∈ s.reps, ¬ s.done.contains r.1 = true ∧
      ∃ q ∈ (imagesOf r.1 e.turns {} []).2, Z = Two q.1.a q.1.b := fun Z hZ =>
    ((hL Z).1 hZ).resolve_left (by simp [Cells.fam])
  refine end_spec (l := l) he hs ⟨fun Z hZ => ?_, fun γ hγ Z hZ => ?_, ?_⟩ (fun Z hZ => ?_) (fun r hr => ?_) ⟨r, hr, ?_⟩
  · obtain ⟨r, hr, _, q, hq, rfl⟩ := hL' Z hZ
    exact ((images_spec he hgr (hs.reps r hr).2.sub).1 q hq).1
  · obtain ⟨r, hr, h3, q, hq, rfl⟩ := hL' Z hZ
    obtain ⟨q', hq', e1⟩ := (images_spec he hgr (hs.reps r hr).2.sub).2 γ hγ q hq
    exact (hL _).2 (Or.inr ⟨r, hr, h3, q', hq', e1.symm⟩)
  · rw [Bool.or_eq_true, decide_eq_true_iff, he.dEq, Cells.lengthFrom_eq, Nat.zero_add, bne_iff_ne] at hv
    rcases hv with hv | hv
    · rcases Nat.eq_zero_or_pos (d - 2) with h0 | h0
      · have : l.fam = [] := List.length_eq_zero_iff.1 (by omega)
        exact vanishes_of_common (0 : Fin 192) (fun Z hZ => by
          change Z ∈ l.fam at hZ
          rw [this] at hZ; simp at hZ) _
      · exact vanishes_few _ _ h0 (by omega)
    · obtain ⟨-, m2⟩ := Cells.meet_spec l (~~~0) (~~~0)
      have : (Two (l.meet (~~~0) (~~~0)).1 (l.meet (~~~0) (~~~0)).2).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h3
        have h4 := toSet_inj (m := ⟨(l.meet (~~~0) (~~~0)).1, (l.meet (~~~0) (~~~0)).2, 0⟩) (n := ⟨0, 0, 0⟩)
          (h3.trans two_zero.symm)
        rw [Mask.mk.injEq] at h4
        exact hv (by rw [h4.1, h4.2.1]; decide)
      obtain ⟨v, hv'⟩ := this
      exact vanishes_of_common v (fun Z hZ => m2 Z hZ hv') _
  · obtain ⟨r, hr, _, q, hq, rfl⟩ := hL' Z hZ
    exact ⟨_, ⟨r, hr, rfl⟩, ((images_spec he hgr (hs.reps r hr).2.sub).1 q hq).2⟩
  · have := h1 r hr
    rw [Bool.or_eq_true] at this
    exact this.imp_right holds_spec.1
  · rw [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact ⟨h2.1, fun h3 => by rw [holds_spec.2 h3] at h2; exact absurd h2.2 (by decide)⟩

/-! ### The loop -/

theorem popEasy_spec (n : ℕ) (a : Array (List Entry)) : ∀ (fuel k : ℕ),
    (∀ q ∈ (popEasy n a fuel k).1, ∃ k, q ∈ a.getD k []) ∧
      ∀ k', ∀ q ∈ (popEasy n a fuel k).2.getD k' [], q ∈ a.getD k' []
  | 0, k => ⟨by simp [popEasy], fun _ _ h => h⟩
  | fuel + 1, k => by
    unfold popEasy
    split
    · exact popEasy_spec n a fuel (k + 1)
    · refine ⟨fun q hq => ⟨k, List.mem_of_mem_take hq⟩, fun k' q hq => ?_⟩
      rw [getD_setIf] at hq
      split_ifs at hq with h
      · rw [← h.1]; exact List.mem_of_mem_drop hq
      · exact hq

/-- The answer of the recursion for one ray. -/
theorem rec_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) {rec : Solver}
    (hrec : Works M rec) {it : Entry} (hx : IsItem M w it.1) {f f' : Frame} {l : List Item}
    {ns : List Nb} (hr : rec it.1.1 (e.d - 1) (e.G.filter fun g => g.act it.1.1 == it.1.1) f = (some l, f'))
    (h : e.expand it.1.2 l = some ns) : Full M w d G it.1 ns := by
  have hsub : ∀ j ∈ it.1.1.toSet, j ∈ w.toSet := fun j hj => hx.2.sub hj
  have hz : InRows rows it.1.1 := fun p hp h1 => he.sub p hp ((mem_mask hp).1 (hsub _ ((mem_mask hp).2 h1)))
  have hdz := hx.2.dim.1
  have hd' : Cone.dim E it.1.1.toSet ≤ d - 1 := by omega
  have hG' : Auts E it.1.1 (e.G.filter fun g => g.act it.1.1 == it.1.1) := fun g hg => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
    exact ⟨(he.auts g (he.GEq ▸ h1)).1, eq_of_beq h2⟩
  have hGG : gens (e.G.filter fun g => g.act it.1.1 == it.1.1) ⊆ gens G := by
    rintro γ ⟨g, hg, hr⟩
    exact ⟨g, he.GEq ▸ (List.mem_filter.1 hg).1, hr⟩
  have hx0 : ∃ x0 ∈ E, ∀ j ∈ it.1.1.toSet, 0 < x0 j := by
    obtain ⟨x0, h1, h2⟩ := he.inside
    exact ⟨x0, h1, fun j hj => h2 j (hsub j hj)⟩
  rw [he.dEq] at hr
  exact expand_spec he hx hG' hGG (hrec it.1.1 (d - 1) _ f f' l hz hd' hG' hx0 hr) hd h

/-- The answer of the direct method for one ray. -/
theorem direct_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) {it : Entry}
    (hx : IsItem M w it.1) {lim : ℕ} {f f' : Frame} {l : List Item} {ns : List Nb}
    (hs : solve e.rows it.1.1 (e.d - 1) lim f = (some l, f')) (h : e.expand it.1.2 l = some ns) :
    Full M w d G it.1 ns := by
  have hz : InRows rows it.1.1 := fun p hp h1 => he.sub p hp ((mem_mask hp).1 (hx.2.sub ((mem_mask hp).2 h1)))
  have hdz := hx.2.dim
  rw [he.rowsEq, he.dEq] at hs
  exact expand_spec he hx (G' := []) (fun g hg => by simp at hg) (by rintro γ ⟨g, hg, _⟩; simp at hg)
    (solve_sound M he.size hz (by omega) [] hs) hd h

theorem deep_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) {rec : Solver}
    (hrec : Works M rec) {it : Entry} (hx : IsItem M w it.1) {f f' : Frame} {ns : List Nb}
    (h : e.deep rec it f = (some ns, f')) : Full M w d G it.1 ns := by
  unfold Plan.deep at h
  dsimp only at h
  rw [Prod.mk.injEq] at h
  obtain ⟨h, -⟩ := h
  obtain ⟨l, hl, h3⟩ := Option.bind_eq_some_iff.1 h
  split at hl
  · rename_i l' f1 hs
    simp only [Option.some.injEq] at hl
    exact direct_spec he hd hx (hl ▸ hs) h3
  · rename_i f1 hs
    exact rec_spec he hd hrec hx (Prod.ext hl rfl) h3

theorem force_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) {rec : Solver}
    (hrec : Works M rec) : ∀ (l : List Found) (s : Walk) (f f' : Frame) (s' : Walk), WalkOk M w d G s →
      (∀ u ∈ l, u.1.1 ∈ s.reps ∧ ∀ ns, u.2 = some ns → Full M w d G u.1.1 ns) →
        e.force rec l s f = (some s', f') → WalkOk M w d G s'
  | [], s, f, f', s', hs, _, h => by
    unfold Plan.force at h
    rw [Prod.mk.injEq, Option.some.injEq] at h
    exact h.1 ▸ hs
  | (it, some ns) :: l, s, f, f', s', hs, hl, h => by
    unfold Plan.force at h
    obtain ⟨h1, h2⟩ := hl _ List.mem_cons_self
    obtain ⟨i1, i2⟩ := finish_spec e hs h1 (h2 ns rfl)
    exact force_spec he hd hrec l _ f f' s' i1 (fun u hu =>
      ⟨i2.reps _ (hl u (List.mem_cons_of_mem _ hu)).1, (hl u (List.mem_cons_of_mem _ hu)).2⟩) h
  | (it, none) :: l, s, f, f', s', hs, hl, h => by
    unfold Plan.force at h
    obtain ⟨h1, -⟩ := hl _ List.mem_cons_self
    split at h
    · simp at h
    rename_i a f1 hr
    split at h
    · simp at h
    rename_i ns hx
    obtain ⟨i1, i2⟩ := finish_spec e hs h1 (rec_spec he hd hrec (hs.reps _ h1) hr hx)
    exact force_spec he hd hrec l _ f1 f' s' i1 (fun u hu =>
      ⟨i2.reps _ (hl u (List.mem_cons_of_mem _ hu)).1, (hl u (List.mem_cons_of_mem _ hu)).2⟩) h

theorem plan_run_spec {e : Plan} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d) {rec : Solver}
    (hrec : Works M rec) : ∀ (fuel : ℕ) (s : Walk) (f f' : Frame) (ans : List Item), WalkOk M w d G s →
      e.run rec fuel s f = (some ans, f') → Sound M w d G ans := by
  intro fuel
  induction fuel with
  | zero => intro s f f' ans _ h; simp [Plan.run] at h
  | succ fuel ih =>
    intro s f f' ans hs h
    unfold Plan.run at h
    split at h
    · rename_i hq
      rw [Bool.and_eq_true] at hq
      rw [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]; exact quit_spec he hs hq.2
    obtain ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    dsimp only at h
    obtain ⟨p1, p2⟩ := popEasy_spec 128 easy 128 0
    generalize popEasy 128 easy 128 0 = pe at h p1 p2
    obtain ⟨now, easy'⟩ := pe
    dsimp only at h p1 p2
    have hs0 : WalkOk M w d G ⟨known, reps, done, easy', hard, must, pending, cover, aside, wall⟩ :=
      ⟨hs.known, hs.reps, fun k q hq => hs.easy k q (p2 k q hq), hs.hard, hs.must, hs.done, hs.aside, hs.wall, hs.wallReps⟩
    split at h
    · -- several easy rays
      rename_i it now
      have hin : ∀ q ∈ it :: now, q.1 ∈ reps := fun q hq => by
        obtain ⟨k, hk⟩ := p1 q hq
        exact hs.easy k q hk
      have hla := lookAll_spec (f := f) he hd e.L.lim1 32 (l := it :: now) fun q hq => hs.reps _ (hin q hq)
      generalize e.lookAll e.L.lim1 32 (it :: now) f = lf at h hla
      obtain ⟨l, f1⟩ := lf
      dsimp only at h hla
      exact ih _ _ _ _ (absorb_spec e l _ hs0 fun u hu => ⟨hin _ (hla u hu).1, (hla u hu).2⟩) h
    · -- the expensive rays
      rename_i it hard' must'
      split at h
      · split at h
        · simp at h
        rename_i l f1 hdeep
        have hit := hs0.hard it List.mem_cons_self
        have hf := deep_spec he hd hrec (hs.reps _ hit) hdeep
        have hs1 : WalkOk M w d G ⟨known, reps, done, easy', hard', must, pending, cover, aside, wall⟩ :=
          ⟨hs0.known, hs0.reps, hs0.easy, fun q hq => hs0.hard q (List.mem_cons_of_mem _ hq), hs0.must, hs0.done,
            hs0.aside, hs0.wall, hs0.wallReps⟩
        exact ih _ _ _ _ (finish_spec e hs1 hit hf).1 h
      · rename_i hc
        rw [Bool.or_eq_true, Bool.or_eq_true, not_or, not_or, decide_eq_true_iff, he.dEq, Bool.not_eq_true',
          Bool.not_eq_false] at hc
        have hs1 : WalkOk M w d G ⟨known, reps, done, easy', [], [], pending, cover, aside, wall⟩ :=
          ⟨hs0.known, hs0.reps, hs0.easy, fun q hq => absurd hq List.not_mem_nil,
            fun q hq => absurd hq List.not_mem_nil, hs0.done, hs0.aside, hs0.wall, hs0.wallReps⟩
        refine ih _ _ _ _ (sweep_spec he hc.1.2 (by omega) _ _ _ _ hs1 fun q hq => ?_) h
        rcases List.mem_append.1 hq with hq | hq
        · exact hs0.hard q hq
        · exact hs0.must q hq
    · -- rays that have to be visited
      rename_i it must' _
      have hin : ∀ q ∈ (it :: must').take 6, q.1 ∈ reps := fun q hq => hs0.must q (List.mem_of_mem_take hq)
      have hla := lookAll_spec (f := f) he hd e.L.lim2 1 (l := (it :: must').take 6) fun q hq => hs.reps _ (hin q hq)
      generalize e.lookAll e.L.lim2 1 ((it :: must').take 6) f = lf at h hla
      obtain ⟨l, f1⟩ := lf
      dsimp only at h hla
      split at h
      · simp at h
      rename_i s1 f2 hforce
      have hs1 : WalkOk M w d G ⟨known, reps, done, easy', [], (it :: must').drop 6, pending, cover, aside, wall⟩ :=
        ⟨hs0.known, hs0.reps, hs0.easy, hs0.hard, fun q hq => hs0.must q (List.mem_of_mem_drop hq), hs0.done,
          hs0.aside, hs0.wall, hs0.wallReps⟩
      exact ih _ _ _ _ (force_spec he hd hrec l _ f1 f2 s1 hs1 (fun u hu => ⟨hin _ (hla u hu).1, (hla u hu).2⟩)
        hforce) h
    · split at h
      · rename_i hc
        rw [Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]
        exact closed_spec he (s := ⟨known, reps, done, easy', [], [], pending, cover, aside, wall⟩) hs0 hc
      · simp at h

/-- **The quicker traversal is correct.** -/
theorem list_sound (M : Model E rows pos) (h192 : rows.size ≤ 192) (L : Limits) (first : Bool) : ∀ n : ℕ,
    Works M (list L rows first n) := by
  intro n
  induction n generalizing first with
  | zero => intro w d G f f' ans _ _ _ _ h; simp [list] at h
  | succ n ih =>
    intro w d G f f' ans hw hd hG hin h
    unfold list at h
    split at h
    · rename_i l f1 hsol
      rw [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]
      split_ifs at hsol
      · simp at hsol
      · exact solve_sound M h192 hw hd G hsol
    · rename_i f1 hsol
      dsimp only at h
      generalize easyRay rows _ w d 24 f1 1000 #[] = fx at h
      obtain ⟨f2, x⟩ := fx
      dsimp only at h
      split at h
      · simp at h
      rename_i z hz
      split at h
      · simp at h
      rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_iff, not_or, not_lt, not_not, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨⟨hd2, hx37⟩, hzw⟩, hwc⟩ := hc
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
      have h128 : ∀ p ∈ w.toSet, p.val < 128 := by
        intro p hp
        by_contra hn
        rw [mem_toSet, has_eq, Mask.word, ite_eq_right (by omega), ite_eq_right hn, hwc] at hp
        simp at hp
      have hfits : (makePlan L rows w d G).Fits M w d G := by
        refine ⟨rfl, rfl, rfl, rfl, h192, hw, hG, hd2, hin, h128, fun ps hps p hp => chain_spec _ _ _ ps hps p hp, rfl,
          fun hgr γ hγ δ hδ => isGroup_spec hw (fun g hg => ?_) hgr hγ hδ⟩
        obtain ⟨⟨γ, h1, _⟩, h2⟩ := hG g hg
        exact ⟨γ, h1, h2⟩
      have hempty : WalkOk M w d G (Walk.empty rows.size) := by
        refine ⟨fun m hm => ?_, by simp [Walk.empty], fun k q hq => ?_, by simp [Walk.empty], by simp [Walk.empty],
          fun c hc => ?_, fun c hc => ?_, ⟨by simp [Walk.empty, Shelf.cells, Cells.fam], by simp [Walk.empty, Shelf.cells, Cells.fam],
            vanishes_of_common (0 : Fin 192) (by simp [Walk.empty, Shelf.cells, Cells.fam]) _⟩, by simp [Walk.empty, Shelf.cells, Cells.fam]⟩
        · simp [Walk.empty] at hm
        · change q ∈ (Array.replicate 128 []).getD k [] at hq
          by_cases hk : k < 128
          · rw [getD_lt _ _ (by simpa using hk)] at hq; simp at hq
          · rw [getD_ge _ _ (by simpa using hk)] at hq; simp at hq
        · simp [Walk.empty] at hc
        · simp [Walk.empty] at hc
      refine plan_run_spec hfits hd (ih _) _ _ _ f' ans (record_spec _ x _ _ hempty ?_).1 h
      intro n hn
      rw [List.mem_singleton.1 hn]
      refine ⟨join_item (x := x) (t := x) hx37 hx37 (a := 0) (c := 1) (z := z) ?_, settle_sim hG h128 hfits.chainEq hx.2.sub⟩
      have e1 : (fun j => ((1 : ℤ) : ℝ) * M.val x j - ((0 : ℤ) : ℝ) * M.val x j) = M.val x := by
        funext j; push_cast; ring
      rw [e1]; exact hx.2

end NineSites.Topo
