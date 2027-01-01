import Frontier
import NineSites.TraverseSound
import NineSites.MatchSound

/-!
The traversal may permute work across different cones and reuse a starting
basis. The local conditions and the final coverage theorem are those of
NineSites/TraverseSound.lean and NineSites/MatchSound.lean.
-/
namespace NineSites.Topo.Front
open Finset Module NineSites.Cone NineSites.Sep ParallelMasks MaskFilter

set_option autoImplicit false

variable {E : Submodule ℝ (Fin 192 → ℝ)} {rows : Array Row}
variable {M : Model E rows pos} {w : Mask} {d : ℕ} {G : List Sym}

theorem worker_spec {e : Env} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d)
    {rec : Solver} (hrec : Works M rec) (k : ℕ) (f : Frame)
    (s u : St) (q : Entry) (hs : Inv M w d G s) (hz : q.1 ∈ s.reps)
    (h : consume e k s (worker e rec (e.G.map attach) k f q) = some u) :
    Inv M w d G u ∧ ∀ r ∈ s.reps, r ∈ u.reps := by
  rcases q with ⟨⟨z,x⟩,size⟩
  change (z,x) ∈ s.reps at hz
  have hx := hs.reps _ hz
  obtain ⟨hx37, hxc⟩ := id hx
  simp only at hx37 hxc
  have hzw : ∀ j ∈ z.toSet, j ∈ w.toSet := fun j hj => hxc.sub hj
  have hdz := hxc.dim
  have hzr : InRows rows z := fun p hp h1 =>
    he.sub p hp ((mem_mask hp).1 (hzw _ ((mem_mask hp).2 h1)))
  unfold worker at h
  dsimp only at h
  generalize hsol : solve e.rows z (e.d - 1) (if k < 128 then 320000 else 6500000) f = sol at h
  split at h
  · simp only [consume, Option.some.injEq] at h
    subst u
    refine ⟨⟨hs.known, hs.reps, ?_, hs.done, hs.dim⟩, fun _ hr => hr⟩
    intro i q hq
    change q ∈ (s.stacks.modify (k+128) (((z,x),size) :: ·)).getD i [] at hq
    rw [getD_modify] at hq
    split_ifs at hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hz
      · exact hs.stack _ _ hq
    · exact hs.stack _ _ hq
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
  · simp [consume] at h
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
  · simp [consume] at h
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
  simp only [consume, candidate_eq, fold_eq, Option.some.injEq] at h
  subst u
  have hs' : Inv M w d G ⟨s.known, s.reps, s.done, s.stacks, s.pending - size,
        s.aim, bump false e.rows.size (e.closure z) s.cover⟩ :=
      ⟨hs.known, hs.reps, hs.stack, hs.done, hs.dim⟩
  obtain ⟨v1, v2, v3⟩ := visit_spec he.GEq he.auts hx hxs' hall l _ hl.item hs'
  refine ⟨⟨v1.known, v1.reps, v1.stack, fun c hc => ?_, fun _ _ => hdw⟩, v2.reps⟩
  dsimp only at hc
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | hc
  · refine ⟨⟨_, v2.reps _ hz, rfl⟩, ?_, _, hray, hxc.zero⟩
    exact seen_of_near he.auts.gens hray hxc.zero hG' (by
      rintro γ ⟨g, hg, hr⟩
      exact ⟨g, he.GEq ▸ (List.mem_filter.1 hg).1, hr⟩) hl v3
  · exact v1.done c hc



theorem applyAll_spec {e : Env} (he : e.Fits M w d G) (hd : Cone.dim E w.toSet ≤ d)
    {rec : Solver} (hrec : Works M rec) (k : ℕ) (f : Frame)
    (qs : List Entry) (s u : St) (hs : Inv M w d G s) (hq : ∀ q ∈ qs, q.1 ∈ s.reps)
    (h : applyAll e k (qs.map (worker e rec (e.G.map attach) k f)) s = some u) :
    Inv M w d G u := by
  induction qs generalizing s with
  | nil =>
    simp only [List.map_nil, applyAll, Option.some.injEq] at h
    exact h ▸ hs
  | cons q qs ih =>
    rw [List.map_cons, applyAll] at h
    split at h
    · simp at h
    rename_i t ht
    obtain ⟨ht1,ht2⟩ := worker_spec he hd hrec k f s t q hs (hq _ List.mem_cons_self) ht
    exact ih t ht1 (fun a ha => ht2 _ (hq a (List.mem_cons_of_mem _ ha))) h

theorem walk_spec (cfg : Params) {e : Env} (he : e.Fits M w d G)
    (hd : Cone.dim E w.toSet ≤ d) {rec : Solver} (hrec : Works M rec)
    (f : Frame) (fuel : ℕ) (s : St) (ans : List Item) (hs : Inv M w d G s)
    (h : walk cfg e rec (e.G.map attach) f fuel s = some ans) :
    Sound M w d G ans := by
  induction fuel generalizing s with
  | zero => simp [walk] at h
  | succ fuel ih =>
    rw [walk] at h
    split at h
    · split at h
      · rename_i hst
        rw [Option.some.injEq] at h
        rw [← h]
        exact stops_spec he hs hst
      · simp at h
    rename_i k _
    split at h
    · rename_i hst
      rw [Option.some.injEq] at h
      rw [← h]
      unfold Env.stopNow at hst
      split at hst
      · exact stops_spec he hs hst
      · exact absurd hst (by decide)
    simp only [record_eq, parallel_eq] at h
    split at h
    · simp at h
    rename_i u hu
    refine ih u ?_ h
    refine applyAll_spec he hd hrec k f _ _ u ?_ ?_ hu
    · refine ⟨hs.known,hs.reps,?_,hs.done,hs.dim⟩
      intro i q hq
      dsimp only at hq
      rw [getD_setIf] at hq
      split_ifs at hq
      · exact hs.stack k q (List.mem_of_mem_drop hq)
      · exact hs.stack i q hq
    · intro q hq
      exact hs.stack k q (List.mem_of_mem_take hq)

theorem outer_sound (cfg : Params) (M : Model E rows pos) (h192 : rows.size ≤ 192) : ∀ (n lim : ℕ),
    Works M (outer cfg rows lim n) := by
  intro n
  cases n with
  | zero => intro lim w d G f f' ans _ _ _ _ h; simp [outer] at h
  | succ n =>
    intro lim w d G f f' ans hw hd hG hin h
    rw [outer] at h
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
      generalize firstRay cfg rows _ w d f1 = fx at h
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
      rw [Prod.mk.injEq] at h
      refine walk_spec cfg (d := d) (G := G) ⟨rfl, rfl, rfl, rfl, h192, hw, hG, hd2, hin⟩ hd
        (enum_sound M h192 n 3000000) _ _ _ ans ?_ h.1
      refine (note_spec (G := G) (d := d) (y := fun _ => x) ?_ hG hempty hx).1
      rfl

open NineSites.Met NineSites.Mom

theorem visitBatch_sound (cfg : Params) {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {lim n : ℕ} {auts l : List Signed}
    (h : visitBatch cfg data find x lim auts = some (n, l)) (h37 : dim (En 9) univ ≤ 37) :
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T := by
  unfold visitBatch at h
  split at h
  · simp at h
  rename_i hpt
  rw [Bool.not_eq_true', Bool.not_eq_false] at hpt
  dsimp only at h
  split at h
  · simp at h
  rename_i h192
  rw [Array.size_map, not_lt] at h192
  obtain ⟨P, ws, hT⟩ := exists_tight x h192
  set tight := (codes.filter fun q => ev x q.row == 0).toArray with htight
  split at h
  · simp at h
  rename_i haut
  rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at haut
  obtain ⟨ha1, ha2⟩ := haut
  split at h
  · simp at h
  rename_i items henum
  rw [Option.map_eq_some_iff] at h
  obtain ⟨l', hcov, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  -- the point
  unfold isPoint at hpt
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hpt
  obtain ⟨⟨_, hx0⟩, hnn⟩ := hpt
  have hcand : Cand (En 9) univ (zset univ (vecOf 9 x)) (vecOf 9 x) := by
    refine ⟨vecOf_mem 9 x, fun q _ => ?_, ?_, rfl⟩
    · rw [← ev_enc, ← codeOf_row]
      exact_mod_cast of_decide_eq_true (List.all_eq_true.1 hnn _ (codeOf_mem q))
    · by_contra hn
      push Not at hn
      have := (slack_inj (by norm_num) (matOf_mat 9 x) (funext fun q => hn q (mem_univ _))).1
      exact hx0.ne' (by exact_mod_cast this)
  have hd := hcand.dim
  -- symmetries
  set w := firstMask (tight.map Code.row).size with hw
  have hwP : w.toSet = P := hT.first
  have hsym : ∀ s ∈ auts, ∃ hs : s.ok = true, ∃ γ : Equiv.Perm (Fin 192),
      Rep (Sym.make (rowTable tight s)) γ ∧ img γ P = P ∧ ∀ t r, Mat t r →
        tw γ⁻¹ (loc P ws (slack t r)) = loc P ws (slack t (pull s.sgn (s.map hs) r)) := by
    intro s hs
    have h1 := List.all_eq_true.1 ha1 s hs
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.1 ha2 _ (List.mem_map_of_mem hs)
    rw [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨γ, hγ⟩ := exists_perm h2.1
    have hrep := rep_of_perm hγ
    have hfix : img γ P = P := by rw [← hwP, ← hrep, h2.2]
    exact ⟨h1.1, γ, hrep, hfix, fun t r hr => tab_spec hT h1.1 h1.2 hγ hfix hr⟩
  have hAuts : Auts ((En 9).map (loc P ws)) w (auts.map fun s => Sym.make (rowTable tight s)) := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hg
    obtain ⟨hok, γ, hrep, hfix, hrow⟩ := hsym s hs
    refine ⟨⟨γ, hrep, ?_⟩, toSet_inj (by rw [hrep, hwP, hfix])⟩
    have : γ⁻¹ ∈ Pres ((En 9).map (loc P ws)) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨t, r, hr, rfl⟩ := mem_En.1 hy
      rw [hrow t r hr]
      exact Submodule.mem_map_of_mem (slack_mem (hr.pull _ _))
    have h1 := Pres.inv this
    rwa [inv_inv] at h1
  -- the enumeration
  have hsound : Sound hT.model w 36 (auts.map fun s => Sym.make (rowTable tight s)) items := by
    refine outer_sound cfg hT.model (by simpa using h192) 40 lim w 36 _ Frame.init _ items ?_ ?_ hAuts ?_
      (Prod.ext henum rfl)
    · intro p hp h1
      exact (has_firstMask _ (by simpa using h192) p hp).1 h1
    · rw [hwP]
      refine dim_loc.trans ?_
      rw [hT.image]; omega
    · refine ⟨_, Submodule.mem_map_of_mem inner_mem, fun p hp => ?_⟩
      rw [hwP] at hp
      rw [loc_mem hp]; exact one_pos_slack _
  have hray : Cone.Ray (En 9) univ (vecOf 9 x) := by
    refine hd.2 ?_
    have h1 := hsound.dim
    rw [hwP] at h1
    have h2 := dim_loc (P := P) (ws := ws) (E := En 9)
    rw [h1, hT.image] at h2
    omega
  refine ⟨hray, ?_, fun T hT1 hT2 v hv hn => ?_⟩
  · rw [← hT.image]
    refine card_image_le.trans ((card_le_card (subset_univ P)).trans ?_)
    simp
  -- traces of members of `T`
  let Tr : Set (Finset (Fin 192)) := {A | A ≠ P ∧ ∃ t r, Mat t r ∧ Cone.Ray (En 9) univ (slack t r) ∧
    zset univ (slack t r) ∈ T ∧ A = zset P (loc P ws (slack t r))}
  have hv' : Cone.Ray (En 9) (P.image ws) v := by rw [hT.image]; exact hray.tangent hv hn
  obtain ⟨it, hit, hsim⟩ := hsound.all (loc P ws v) (by rw [hwP]; exact ray_loc hv')
  rw [hwP] at hsim
  obtain ⟨_, hmatch⟩ := cover_spec items [] _ hcov
  have h0 : it.1.toSet ∈ Tr := by
    obtain ⟨j, s, hhit, hz⟩ := hmatch it hit
    obtain ⟨a1, a2⟩ := hT1 j s hhit
    have hmat := matOf_mat 9 (pulled (data.getD j #[]) s)
    refine ⟨?_, _, _, hmat, a1, a2, ?_⟩
    · have hc := (hsound.item it hit).2
      rw [hwP] at hc
      intro e
      obtain ⟨p, hp, hne⟩ := hc.ne
      rw [← e, ← hc.zero] at hp
      exact hne (mem_zset.1 hp).2
    · obtain ⟨_, b2⟩ := zeroSet_spec _ (fun p => hT.model.val (pulled (data.getD j #[]) s) (pos p)) _ _ _
        (fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          have hp := List.mem_range.1 hp
          exact ⟨lt_of_lt_of_le hp (by simpa using h192), hT.model.row p hp _⟩) hz
      ext p
      rw [mem_toSet, b2 _ p.isLt, has_empty, pos_eq, mem_zset]
      have h1 : (∃ q ∈ (List.range (tight.map Code.row).size).map
          (fun p => (p, (tight.map Code.row).getD p default)), q.1 = p.val) ↔ p ∈ P := by
        rw [hT.mem]
        constructor
        · rintro ⟨q, hq, e⟩
          obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hq
          rw [← e]; simpa using hp'
        · intro hp
          exact ⟨_, List.mem_map.2 ⟨p.val, by simpa using hp, rfl⟩, rfl⟩
      rw [h1]
      exact ⟨fun h => h.resolve_left (by decide), Or.inr⟩
  have hTr : zset P (loc P ws v) ∈ Tr := by
    refine closed_of_inv (fun γ hγ Z hZ => ?_) hsim h0
    obtain ⟨g, hg, hrep⟩ := hγ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hg
    obtain ⟨hok, δ, hrep', hfix, hrow⟩ := hsym s hs
    obtain rfl := hrep.unique hrep'
    obtain ⟨hZP, t, r, hr, b1, b2, rfl⟩ := hZ
    have hfix' : img γ⁻¹ P = P := by conv_lhs => rw [← hfix, img_inv]
    refine ⟨fun e => hZP ?_, t, _, hr.pull s.sgn (s.map hok), ray_pull hr b1 _ (Signed.bij hok),
      hT2 s hs hok t r hr b1 b2, ?_⟩
    · exact img_inj (e.trans hfix'.symm)
    · rw [← hrow t r hr, ← hfix', zset_tw, hfix']
  obtain ⟨hne, t, r, hr, b1, b2, e⟩ := hTr
  have htr : ∀ q ∈ zset univ (vecOf 9 x), v q = 0 ↔ slack t r q = 0 := by
    intro q hq
    rw [← hT.image] at hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have h1 := mem_zset_loc (P := P) (ws := ws) (y := v) (p := p)
    have h2 := mem_zset_loc (P := P) (ws := ws) (y := slack t r) (p := p)
    rw [e, h2] at h1
    exact ((and_congr_right_iff.1 h1) hp).symm
  have key := hn.third hray hv b1 (fun q hq => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hq
      exact mem_zset.2 ⟨mem_univ _, (htr q h1).1 (mem_zset.1 h2).2⟩) (fun e' => hne (by
      ext p
      rw [mem_zset_loc]
      refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
      have hq : ws p ∈ zset univ (vecOf 9 x) := by rw [← hT.image]; exact mem_image_of_mem _ hp
      exact (htr _ hq).2 (mem_zset.1 (e' ▸ hq)).2))
  rw [← key]; exact b2

#print axioms visitBatch_sound
end NineSites.Topo.Front
