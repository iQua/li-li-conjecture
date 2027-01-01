import NineSites.Place
import NineSites.Fast
import NineSites.SwiftSound

set_option autoImplicit false

/-! # Soundness of the search for neighbors in the list -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-! ### The tangent cone by positions -/

theorem ev_lin (q : RowT 9) (a b c : Array Int) (g h k : ℝ)
    (H : ∀ i < 37, g * (c.getD i 0 : ℝ) = k * (a.getD i 0 : ℝ) + h * (b.getD i 0 : ℝ)) :
    g * vecOf 9 c q = k * vecOf 9 a q + h * vecOf 9 b q := by
  rw [← ev_enc, ← ev_enc, ← ev_enc]
  have h0 := H 0 (by norm_num)
  have h1 := H (enc q).p (entry_lt _ _ q.2.1)
  have h2 := H (enc q).q (entry_lt _ _ (lt_trans q.2.1 q.2.2))
  have h3 := H (enc q).s (entry_lt _ _ q.2.2)
  unfold ev
  generalize (enc q).b = b'
  generalize (enc q).c = c'
  cases b' <;> cases c' <;> simp [-Array.getD_eq_getD_getElem?] <;> linarith

/-- The tight rows of a point. -/
structure Tight (x : Array Int) (tight : Array Code) (P : Finset (Fin 192)) (ws : Fin 192 → RowT 9) :
    Prop where
  size : tight.size ≤ 192
  mem : ∀ p : Fin 192, p ∈ P ↔ p.val < tight.size
  row : ∀ p : Fin 192, p ∈ P → codeOf (ws p) = tight.getD p default
  image : P.image ws = zset univ (vecOf 9 x)

theorem exists_tight (x : Array Int)
    (h : ((codes.filter fun q => ev x q.row == 0).toArray).size ≤ 192) :
    ∃ P ws, Tight x (codes.filter fun q => ev x q.row == 0).toArray P ws := by
  set l := codes.filter fun q => ev x q.row == 0 with hl
  have hmem : ∀ c ∈ l, ∃ q : RowT 9, codeOf q = c := fun c hc =>
    exists_code (List.mem_filter.1 hc).1
  have : ∀ p : Fin 192, ∃ q : RowT 9, p.val < l.toArray.size → codeOf q = l.toArray.getD p default := by
    intro p
    by_cases hp : p.val < l.toArray.size
    · obtain ⟨q, hq⟩ := hmem (l.toArray.getD p default) (by
        rw [getD_lt _ _ hp]; simp)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨⟨(0, 1, 2, false, false), by decide, by decide⟩, fun h => absurd h hp⟩
  choose ws hws using this
  refine ⟨univ.filter fun p => p.val < l.toArray.size, ws, h, fun p => by simp, fun p hp =>
    hws p (by simpa using hp), ?_⟩
  have hz : ∀ q : RowT 9, vecOf 9 x q = 0 ↔ codeOf q ∈ l := by
    intro q
    rw [hl, List.mem_filter, ← ev_enc, codeOf_row, beq_iff_eq]
    constructor
    · intro h; exact ⟨codeOf_mem q, by exact_mod_cast h⟩
    · rintro ⟨_, h⟩; exact_mod_cast h
  ext q
  rw [mem_image, mem_zset, hz]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp : p.val < l.toArray.size := by simpa using hp
    refine ⟨mem_univ _, ?_⟩
    rw [hws p hp, getD_lt _ _ hp]; simp
  · rintro ⟨_, hq⟩
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 hq
    have hn' : n < l.toArray.size := by simpa using hn
    refine ⟨⟨n, by omega⟩, by simpa using hn, codeOf_inj ?_⟩
    rw [hws _ hn', getD_lt _ _ hn']
    simpa using e

variable {x : Array Int} {tight : Array Code} {P : Finset (Fin 192)} {ws : Fin 192 → RowT 9}

def Tight.model (h : Tight x tight P ws) :
    Model ((En 9).map (loc P ws)) (tight.map Code.row) pos where
  val := fun a => loc P ws (vecOf 9 a)
  mem := fun a => Submodule.mem_map_of_mem (vecOf_mem 9 a)
  lin := fun a b c g h' k H j => by
    by_cases hj : j ∈ P
    · rw [loc_mem hj, loc_mem hj, loc_mem hj]; exact ev_lin _ a b c g h' k H
    · simp [loc, hj]
  row := fun p hp a => by
    have hp : p < tight.size := by simpa using hp
    have h1 : (pos p).val = p := pos_val (lt_of_lt_of_le hp h.size)
    have hP : pos p ∈ P := (h.mem _).2 (by rw [h1]; exact hp)
    rw [loc_mem hP, ← ev_enc, ← codeOf_row, h.row _ hP, h1, getD_lt _ _ (by simpa using hp),
      getD_lt _ _ hp, Array.getElem_map]

theorem has_firstMask (n : ℕ) (hn : n ≤ 192) (p : ℕ) (hp : p < 192) :
    (firstMask n).has p = true ↔ p < n := by
  induction n with
  | zero => rw [firstMask, has_empty]; simp
  | succ n ih =>
    rw [firstMask, has_set _ _ _ (by omega) hp, Bool.or_eq_true, ih (by omega), decide_eq_true_iff]
    omega

theorem Tight.first (h : Tight x tight P ws) : (firstMask (tight.map Code.row).size).toSet = P := by
  ext p
  rw [mem_toSet, has_firstMask _ (by simpa using h.size) _ p.isLt, h.mem]
  simp

/-! ### Symmetries -/

theorem exists_perm {g : Sym} (h : g.ok = true) :
    ∃ γ : Equiv.Perm (Fin 192), ∀ p, (γ p).val = g.row p := by
  unfold Sym.ok at h
  rw [Bool.and_eq_true] at h
  have h1 : ∀ p : Fin 192, g.row p < 192 := fun p =>
    of_decide_eq_true (List.all_eq_true.1 h.1 p (List.mem_range.2 p.isLt))
  let f : Fin 192 → Fin 192 := fun p => ⟨g.row p, h1 p⟩
  have hf : Function.Bijective f := Finite.surjective_iff_bijective.1 fun k => by
    obtain ⟨p, hp, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.2 k (List.mem_range.2 k.isLt))
    exact ⟨⟨p, List.mem_range.1 hp⟩, Fin.ext (by simpa using e)⟩
  exact ⟨Equiv.ofBijective f hf, fun p => rfl⟩

theorem rep_of_perm {tab : Array ℕ} {γ : Equiv.Perm (Fin 192)}
    (h : ∀ p, (γ p).val = (Sym.make tab).row p) : Rep (Sym.make tab) γ := by
  intro m
  ext q
  have ht : ∀ p < 192, tab.getD p p < 192 := fun p hp => by
    have := h ⟨p, hp⟩
    have h2 := (γ ⟨p, hp⟩).isLt
    rw [this] at h2; exact h2
  rw [mem_toSet, has_act tab ht m q.isLt, mem_img, mem_toSet]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    have : γ ⟨p, hp⟩ = q := Fin.ext ((h _).trans h2)
    rw [← this, Equiv.symm_apply_apply]; exact h1
  · intro h1
    refine ⟨γ.symm q, (γ.symm q).isLt, h1, ?_⟩
    have := h (γ.symm q)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

/-- A checked symmetry: the rows of a relabeled matrix are the rows of the matrix, permuted. -/
theorem tab_spec (h : Tight x tight P ws) {s : Signed} (hs : s.ok = true) {tab : Array ℕ}
    (ht : tableOk tight (tight.map Code.row) s tab = true) {γ : Equiv.Perm (Fin 192)}
    (hγ : ∀ p, (γ p).val = (Sym.make tab).row p) (hfix : img γ P = P) {t : ℝ}
    {r : Fin 9 → Fin 9 → ℝ} (hr : Mat t r) :
    tw γ⁻¹ (loc P ws (slack t r)) = loc P ws (slack t (pull s.sgn (s.map hs) r)) := by
  unfold tableOk at ht
  rw [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨hsz, ht⟩ := ht
  funext p
  show loc P ws (slack t r) (γ p) = _
  have hiff : γ p ∈ P ↔ p ∈ P := by
    conv_lhs => rw [← hfix]
    rw [mem_img, Equiv.symm_apply_apply]
  by_cases hp : p ∈ P
  · have hp' := (h.mem p).1 hp
    have h1 := List.all_eq_true.1 ht p.val (List.mem_range.2 (by simpa using hp'))
    rw [Bool.and_eq_true, decide_eq_true_iff] at h1
    obtain ⟨h2, h3⟩ := h1
    have h4 : (γ p).val = tab.getD p 0 := by
      rw [hγ]; show tab.getD p p = _
      rw [getD_lt _ _ (by rw [hsz]; simpa using hp'), getD_lt _ _ (by rw [hsz]; simpa using hp')]
    rw [loc_mem (hiff.2 hp), loc_mem hp]
    have h5 : (tight.map Code.row).getD (tab.getD p 0) default = (codeOf (ws (γ p))).row := by
      rw [h.row _ (hiff.2 hp), h4]
      have h6 : tab.getD p 0 < tight.size := by simpa using h2
      rw [getD_lt _ _ (by simpa using h6), getD_lt _ _ h6, Array.getElem_map]
    rw [← h.row p hp, h5] at h3
    exact (sameRow_spec hs h3 hr).symm
  · have h1 : γ p ∉ P := fun h => hp (hiff.1 h)
    simp [loc, hp, h1]

theorem closed_of_inv {J : Type} [Fintype J] [DecidableEq J] {S : Set (Equiv.Perm J)}
    {H : Set (Finset J)} (h : ∀ γ ∈ S, ∀ Z ∈ H, img γ⁻¹ Z ∈ H) {A B : Finset J} (hs : Sim S A B)
    (hA : A ∈ H) : B ∈ H := by
  obtain ⟨γ, hγ, rfl⟩ := hs
  rw [← Subgroup.closure_inv] at hγ
  refine closed_of_gens (S := S⁻¹) (fun δ hδ Z hZ => ?_) ⟨γ, hγ, rfl⟩ hA
  have := h δ⁻¹ hδ Z hZ
  rwa [inv_inv] at this

/-! ### The result -/

/-- An accepted match. -/
structure Hit (data : Array (Array Int)) (l : List Signed) (j : ℕ) (s : Signed) : Prop where
  ok : s.ok = true
  lt : j < data.size
  cut : j = 0 → s ∈ l

theorem cover_spec {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {off : List (Int × Row)} {ws : List (ℕ × Row)} :
    ∀ (items : List Item) (acc l : List Signed), cover data find x off ws items acc = some l →
      (∀ s ∈ acc, s ∈ l) ∧ ∀ it ∈ items, ∃ j s, Hit data l j s ∧
        zeroSet (pulled (data.getD j #[]) s) ws ⟨0, 0, 0⟩ = some it.1
  | [], acc, l, h => by
    simp only [cover, Option.some.injEq] at h
    subst h; simp
  | (c, t) :: items, acc, l, h => by
    unfold cover at h
    split at h
    · simp at h
    rename_i j s _
    split at h
    swap
    · simp at h
    rename_i hc
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    obtain ⟨a, b⟩ := cover_spec items _ l h
    refine ⟨fun s' hs' => a s' ?_, fun it hit => ?_⟩
    · split_ifs
      · exact List.mem_cons_of_mem _ hs'
      · exact hs'
    · rcases List.mem_cons.1 hit with rfl | hit
      · exact ⟨j, s, ⟨h1, h2, fun hj => a s (by rw [ite_eq_left hj]; exact List.mem_cons_self)⟩, h3⟩
      · exact b it hit

theorem one_pos_slack (q : RowT 9) : 0 < slack 1 (fun i j : Fin 9 => if i = j then (1 : ℝ) else 0) q := by
  obtain ⟨⟨i, j, k, b, c⟩, h1, h2⟩ := q
  have h3 : i < k := lt_trans h1 h2
  simp only at h1 h2 h3
  simp [slack, rho, h1.ne, h2.ne, h3.ne]

theorem inner_mem : slack 1 (fun i j : Fin 9 => if i = j then (1 : ℝ) else 0) ∈ En 9 :=
  slack_mem ⟨fun i j => by simp only [eq_comm], fun i => by simp⟩

/-- A program that lists the rays of a cone correctly. -/
def Correct (prog : Array Row → Solver) : Prop :=
  ∀ {E : Submodule ℝ (Fin 192 → ℝ)} {rows : Array Row} (M : Model E rows pos), rows.size ≤ 192 → Works M (prog rows)

/-- **The check of one point.** The point is a ray. Let `T` contain the zero sets of the accepted
matches and be closed under the symmetries used. Then it contains all neighbors. -/
theorem visitWith_sound {prog : Array Row → Solver} (hprog : Correct prog) {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {n : ℕ} {auts l : List Signed}
    (h : visitWith prog data find x auts = some (n, l)) (h37 : dim (En 9) univ ≤ 37) :
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T := by
  unfold visitWith at h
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
    refine hprog hT.model (by simpa using h192) w 36 _ Frame.init _ items ?_ ?_ hAuts ?_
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

/-- What a successful check of one point says. -/
theorem visit_sound {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {lim n : ℕ} {auts l : List Signed}
    (h : visit data find x lim auts = some (n, l)) (h37 : dim (En 9) univ ≤ 37) :
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T :=
  visitWith_sound (prog := fun rows => enum rows lim 40) (fun M h => enum_sound M h 40 lim) h h37

theorem quickVisit_sound {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {L : Limits} {n : ℕ} {auts l : List Signed}
    (h : quickVisit L data find x auts = some (n, l)) (h37 : dim (En 9) univ ≤ 37) :
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T :=
  visitWith_sound (prog := fun rows => list L rows true 40) (fun M h => list_sound M h L true 40) h h37

/-- Both programs give the same information. -/
theorem visited_sound {data : Array (Array Int)} {x : Array Int} (h : Visited data x)
    (h37 : dim (En 9) univ ≤ 37) : ∃ auts l : List Signed,
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T := by
  obtain ⟨find, auts, ⟨n, l⟩, ⟨lim, h⟩ | ⟨L, h⟩⟩ := h
  · exact ⟨auts, l, visit_sound h h37⟩
  · exact ⟨auts, l, quickVisit_sound h h37⟩

end NineSites.Topo
