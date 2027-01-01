import Nested
import FrontSound

namespace NineSites.Topo.Inner
open Front Finset Module NineSites.Cone NineSites.Sep ParallelMasks MaskFilter
set_option autoImplicit false

variable {E : Submodule ℝ (Fin 192 → ℝ)} {rows : Array Row}
variable {M : Model E rows pos} {w : Mask} {d : ℕ} {G : List Sym}

theorem nested_sound (cfg : Params) (M : Model E rows pos) (h192 : rows.size ≤ 192) : ∀ (n lim : ℕ),
    Works M (nested cfg rows n lim) := by
  intro n
  induction n with
  | zero => intro lim w d G f f' ans _ _ _ _ h; simp [nested] at h
  | succ n ih =>
    intro lim w d G f f' ans hw hd hG hin h
    rw [nested] at h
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
      generalize pick cfg rows _ w d f1 = fx at h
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
      refine walk_spec (settings cfg d) (d := d) (G := G) ⟨rfl, rfl, rfl, rfl, h192, hw, hG, hd2, hin⟩ hd
        (ih 0) _ _ _ ans ?_ h.1
      refine (note_spec (G := G) (d := d) (y := fun _ => x) ?_ hG hempty hx).1
      rfl

open NineSites.Met NineSites.Mom

theorem visitNested_sound (cfg : Params) {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {lim n : ℕ} {auts l : List Signed}
    (h : visitNested cfg data find x lim auts = some (n, l)) (h37 : dim (En 9) univ ≤ 37) :
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T := by
  unfold visitNested at h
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
    refine nested_sound cfg hT.model (by simpa using h192) 40 lim w 36 _ Frame.init _ items ?_ ?_ hAuts ?_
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

#print axioms visitNested_sound
end NineSites.Topo.Inner
