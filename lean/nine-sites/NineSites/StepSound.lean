import NineSites.RemoveSound
import NineSites.MovesSound

set_option autoImplicit false

/-! # Soundness of the removal of an orbit -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom NineSites.Sep

/-! ### Matrices as vectors with 37 entries -/

/-- The vector of a matrix that is given as a function of the positions. -/
def vecR (R : ℕ → ℝ) : V37 := fun i => if i.val = 36 then R 0 else R (i.val + 1)

theorem fn_set (v : Array Int) (hv : v.size = 37) {c : ℕ} (hc : c < 37) (a : ℤ)
    (h0 : v.getD c 0 = 0) (X : V37) :
    (v.set! c a).size = 37 ∧ fn (v.set! c a) X = fn v X + a * X ⟨c, hc⟩ := by
  rw [Array.set!_eq_setIfInBounds]
  have e : v.setIfInBounds c a = v.modify c fun _ => a := by
    apply Array.ext
    · simp
    · intro i h1 h2
      rw [Array.getElem_setIfInBounds, Array.getElem_modify]
  refine ⟨by simpa using hv, ?_⟩
  rw [e, fn_modify v hv hc, add_app, smul_app, h0, sub_zero]; rfl

theorem get_set (v : Array Int) {c i : ℕ} (a : ℤ) (h : i ≠ c) : (v.set! c a).getD i 0 = v.getD i 0 := by
  rw [Array.set!_eq_setIfInBounds, getD_set, ite_eq_right (fun e => h e.1)]

theorem vec_apply {r : Row} (hp : 1 ≤ r.p ∧ r.p < 37) (hq : 1 ≤ r.q ∧ r.q < 37)
    (hs : 1 ≤ r.s ∧ r.s < 37) (h1 : r.p ≠ r.q) (h2 : r.p ≠ r.s) (h3 : r.q ≠ r.s) (R : ℕ → ℝ) :
    r.vec.size = 37 ∧ fn r.vec (vecR R) =
      R 0 + sg r.b * R r.p + sg r.c * R r.q + sg (r.b != r.c) * R r.s := by
  have z : ∀ i, (Array.replicate 37 (0 : ℤ)).getD i 0 = 0 := fun i => by
    by_cases h : i < 37 <;> simp [Array.getD, h]
  have z0 : fn (Array.replicate 37 (0 : ℤ)) = 0 := by
    rw [← fn_nil]; exact fn_congr fun i _ => by rw [z]; simp
  unfold Row.vec
  obtain ⟨a1, a2⟩ := fn_set (Array.replicate 37 (0 : ℤ)) (by simp) (c := r.p - 1) (by omega)
    (if r.b then -1 else 1) (z _) (vecR R)
  obtain ⟨b1, b2⟩ := fn_set _ a1 (c := r.q - 1) (by omega) (if r.c then -1 else 1)
    (by rw [get_set _ _ (by omega), z]) (vecR R)
  obtain ⟨c1, c2⟩ := fn_set _ b1 (c := r.s - 1) (by omega) (if r.b == r.c then 1 else -1)
    (by rw [get_set _ _ (by omega), get_set _ _ (by omega), z]) (vecR R)
  obtain ⟨d1, d2⟩ := fn_set _ c1 (c := 36) (by omega) 1
    (by rw [get_set _ _ (by omega), get_set _ _ (by omega), get_set _ _ (by omega), z]) (vecR R)
  refine ⟨d1, ?_⟩
  rw [d2, c2, b2, a2, z0]
  have g : ∀ i (h : i - 1 < 37), 1 ≤ i → i < 37 → vecR R ⟨i - 1, h⟩ = R i := fun i h h1 h2 => by
    unfold vecR
    rw [ite_eq_right (by simp only; omega)]
    congr 1; simp only; omega
  rw [g _ _ hp.1 hp.2, g _ _ hq.1 hq.2, g _ _ hs.1 hs.2]
  have g0 : vecR R ⟨36, by omega⟩ = R 0 := by unfold vecR; simp
  rw [g0]
  cases r.b <;> cases r.c <;> simp [sg] <;> ring

theorem pos_ne : ∀ i j k : Fin 9, i < j → j < k → entry i j ≠ entry i k ∧ entry i j ≠ entry j k ∧
    entry i k ≠ entry j k := by decide +kernel

/-- The functional of a row. -/
noncomputable def rowF (q : RowT 9) : Dual ℝ V37 := fn (codeOf q).row.vec

theorem rowF_spec (q : RowT 9) (R : ℕ → ℝ) : (codeOf q).row.vec.size = 37 ∧ rowF q (vecR R) =
    R 0 + sg (codeOf q).row.b * R (codeOf q).row.p + sg (codeOf q).row.c * R (codeOf q).row.q +
      sg ((codeOf q).row.b != (codeOf q).row.c) * R (codeOf q).row.s := by
  obtain ⟨⟨i, j, k, b, c⟩, h1, h2⟩ := q
  have h1 : i < j := h1
  have h2 : j < k := h2
  obtain ⟨n1, n2, n3⟩ := pos_ne i j k h1 h2
  have key : ∀ r : Row, r.p = entry i j → r.q = entry i k → r.s = entry j k →
      r.vec.size = 37 ∧ fn r.vec (vecR R) =
        R 0 + sg r.b * R r.p + sg r.c * R r.q + sg (r.b != r.c) * R r.s := by
    intro r e1 e2 e3
    refine vec_apply ?_ ?_ ?_ ?_ ?_ ?_ R
    · rw [e1]; exact ⟨entry_pos _ _, entry_lt i j h1⟩
    · rw [e2]; exact ⟨entry_pos _ _, entry_lt i k (h1.trans h2)⟩
    · rw [e3]; exact ⟨entry_pos _ _, entry_lt j k h2⟩
    · rw [e1, e2]; exact n1
    · rw [e1, e3]; exact n2
    · rw [e2, e3]; exact n3
  exact key _ rfl rfl rfl

theorem rowF_slack {t : ℝ} {r : Fin 9 → Fin 9 → ℝ} {R : ℕ → ℝ} (h0 : R 0 = t)
    (h : ∀ i j, r i j = R (place i j)) (q : RowT 9) : rowF q (vecR R) = slack t r q := by
  rw [slack_line h q, (rowF_spec q R).2, h0]

/-- The map from vectors to slacks. -/
noncomputable def lam : V37 →ₗ[ℝ] (RowT 9 → ℝ) := LinearMap.pi rowF

theorem lam_apply (X : V37) (q : RowT 9) : lam X q = rowF q X := rfl

theorem exists_vecR (X : V37) : ∃ R, X = vecR R := by
  refine ⟨fun n => if h : n = 0 then X ⟨36, by omega⟩ else if h : n - 1 < 37 then X ⟨n - 1, h⟩ else 0, ?_⟩
  funext i
  unfold vecR
  by_cases h : i.val = 36
  · rw [ite_eq_left h]; simp only [dite_true]; congr 1; exact Fin.ext h
  · rw [ite_eq_right h]
    have h1 : i.val + 1 - 1 < 37 := by have := i.isLt; omega
    simp

/-- The matrix of a function of the positions. -/
theorem exists_mat (R : ℕ → ℝ) : Mat (R 0) fun i j : Fin 9 => R (place i j) := by
  refine ⟨fun i j => ?_, fun i => by simp [place]⟩
  unfold place
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (fun e => h.ne (Fin.ext e)), ite_eq_left (show i.val < j.val from h),
      ite_eq_right (fun e => h.ne' (Fin.ext e)), ite_eq_right (show ¬ j.val < i.val from h.asymm)]
  · rw [h]
  · rw [ite_eq_right (fun e => h.ne' (Fin.ext e)), ite_eq_right (show ¬ i.val < j.val from h.asymm),
      ite_eq_right (fun e => h.ne (Fin.ext e)), ite_eq_left (show j.val < i.val from h)]

theorem lam_range : LinearMap.range lam = En 9 := by
  ext y
  rw [LinearMap.mem_range, mem_En]
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨R, rfl⟩ := exists_vecR X
    exact ⟨_, _, exists_mat R, funext fun q => (rowF_slack rfl (fun _ _ => rfl) q).symm⟩
  · rintro ⟨t, r, hr, rfl⟩
    obtain ⟨R, h0, hR⟩ := exists_line hr
    exact ⟨vecR R, funext fun q => rowF_slack h0 hR q⟩

theorem lam_inj : Function.Injective lam := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  obtain ⟨R, rfl⟩ := exists_vecR X
  have h : slack (R 0) (fun i j : Fin 9 => R (place i j)) = 0 :=
    funext fun q => ((rowF_slack rfl (fun _ _ => rfl) q).symm.trans (congrFun hX q))
  obtain ⟨h1, h2⟩ := slack_inj (by norm_num) (exists_mat R) h
  have h3 : ∀ e : Fin 37, 1 ≤ e.val → ∃ i j : Fin 9, place i j = e.val := by decide +kernel
  funext i
  unfold vecR
  by_cases h : i.val = 36
  · rw [ite_eq_left h, h1]; rfl
  · rw [ite_eq_right h]
    obtain ⟨a, b, e⟩ := h3 ⟨i.val + 1, by have := i.isLt; omega⟩ (by simp)
    have := h2 a b
    rw [e] at this
    exact this

/-- The vectors on which some rows vanish. -/
noncomputable def SolA (A : Finset (RowT 9)) : Submodule ℝ V37 where
  carrier := {X | ∀ q ∈ A, rowF q X = 0}
  add_mem' := fun h h' q hq => by rw [map_add, h q hq, h' q hq, add_zero]
  zero_mem' := fun q _ => map_zero _
  smul_mem' := fun c X h q hq => by rw [map_smul, h q hq, smul_zero]

theorem mem_solA {A : Finset (RowT 9)} {X : V37} : X ∈ SolA A ↔ ∀ q ∈ A, rowF q X = 0 := Iff.rfl

theorem dim_face_sol (A : Finset (RowT 9)) : Cone.dim (face (En 9) A) univ = finrank ℝ (SolA A) := by
  have e : face (En 9) A = (SolA A).map lam := by
    ext y
    rw [mem_face, ← lam_range, Submodule.mem_map]
    constructor
    · rintro ⟨⟨X, rfl⟩, h⟩; exact ⟨X, fun q hq => h q hq, rfl⟩
    · rintro ⟨X, h, rfl⟩; exact ⟨⟨X, rfl⟩, fun q hq => h q hq⟩
  rw [Cone.dim, e, ← Submodule.map_comp]
  have hinj : Function.Injective ((res univ).comp lam) := by
    intro X Y h
    refine lam_inj (funext fun q => ?_)
    have h1 := congrFun h ⟨q, mem_univ q⟩
    simp only [LinearMap.comp_apply, res_apply] at h1
    exact h1
  exact (Submodule.equivMapOfInjective _ hinj (SolA A)).finrank_eq.symm

theorem dim_nine : Cone.dim (En 9) univ = 37 := by
  have h := dim_face_sol ∅
  have e : face (En 9) ∅ = En 9 := by
    ext y; rw [mem_face]; exact ⟨And.left, fun h => ⟨h, fun j hj => absurd hj (notMem_empty _)⟩⟩
  have e' : SolA ∅ = ⊤ := by
    ext X; exact ⟨fun _ => trivial, fun _ q hq => absurd hq (notMem_empty _)⟩
  rw [e, e', finrank_top, finrank_fin_fun] at h
  exact h

/-! ### Positions of tight rows -/

section
variable {x : Array Int} {P : Finset (Fin 192)} {ws : Fin 192 → RowT 9}

abbrev tightOf (x : Array Int) : Array Code := (codes.filter fun q => ev x q.row == 0).toArray

theorem codes_nodup : codes.Nodup := List.Nodup.of_map _ ternary_nodup

theorem Tight.inj (h : Tight x (tightOf x) P ws) : Set.InjOn ws P := by
  intro p hp p' hp' e
  have h1 := h.row p hp
  have h2 := h.row p' hp'
  rw [e, h2] at h1
  have hp1 := (h.mem p).1 hp
  have hp2 := (h.mem p').1 hp'
  rw [getD_lt _ _ hp1, getD_lt _ _ hp2] at h1
  have hn : (codes.filter fun q => ev x q.row == 0).Nodup := codes_nodup.filter _
  have h3 : (codes.filter fun q => ev x q.row == 0)[p'.val]'(by simpa using hp2) =
      (codes.filter fun q => ev x q.row == 0)[p.val]'(by simpa using hp1) := by simpa using h1
  exact (Fin.ext ((List.Nodup.getElem_inj_iff hn).1 h3)).symm

theorem vecs_size (x : Array Int) : (rowVecs (tightRows x)).size = (tightOf x).size := by
  simp [rowVecs, tightRows]

theorem rows_length (x : Array Int) : (tightRows x).length = (tightOf x).size := by
  simp [tightRows]

theorem Tight.vecs (h : Tight x (tightOf x) P ws) {p : Fin 192} (hp : p ∈ P) :
    fn ((rowVecs (tightRows x)).getD p #[]) = rowF (ws p) ∧
      ((rowVecs (tightRows x)).getD p #[]).size = 37 := by
  have hp' := (h.mem p).1 hp
  have e : (rowVecs (tightRows x)).getD p #[] = (codeOf (ws p)).row.vec := by
    rw [h.row p hp, getD_lt _ _ (by rw [vecs_size]; exact hp'), getD_lt _ _ hp']
    simp [rowVecs, tightRows]
  rw [e]
  exact ⟨rfl, (rowF_spec (ws p) fun _ => 0).1⟩

theorem Tight.rows (h : Tight x (tightOf x) P ws) : Topo.Rows (rowVecs (tightRows x)) := by
  have hle : (tightOf x).size ≤ 192 := h.size
  have hle' : (rowVecs (tightRows x)).size ≤ 192 := by rw [vecs_size]; exact hle
  have key : ∀ q (hq : q < (rowVecs (tightRows x)).size), (⟨q, hq.trans_le hle'⟩ : Fin 192) ∈ P :=
    fun q hq => (h.mem _).2 (by rw [← vecs_size]; exact hq)
  refine ⟨hle', fun q hq => (h.vecs (key q hq)).2, fun q hq e => ?_⟩
  have h1 := (h.vecs (key q hq)).1
  simp only at h1
  rw [e] at h1
  have h2 := (rowF_spec (ws ⟨q, hq.trans_le hle'⟩) fun n => if n = 0 then 1 else 0).2
  rw [← h1] at h2
  have h3 : ∀ q : RowT 9, (codeOf q).row.p ≠ 0 ∧ (codeOf q).row.q ≠ 0 ∧ (codeOf q).row.s ≠ 0 :=
    fun q => ⟨Nat.ne_of_gt (entry_pos _ _), Nat.ne_of_gt (entry_pos _ _), Nat.ne_of_gt (entry_pos _ _)⟩
  obtain ⟨g1, g2, g3⟩ := h3 (ws ⟨q, hq.trans_le hle'⟩)
  simp [g1, g2, g3] at h2

open Classical in
/-- The positions of the rows in `Z`. -/
noncomputable def posOf (P : Finset (Fin 192)) (ws : Fin 192 → RowT 9) (Z : Finset (RowT 9)) : Finset (Fin 192) :=
  P.filter fun p => ws p ∈ Z

theorem mem_posOf {Z : Finset (RowT 9)} {p : Fin 192} : p ∈ posOf P ws Z ↔ p ∈ P ∧ ws p ∈ Z := by
  classical
  unfold posOf; exact Finset.mem_filter

theorem mem_zero {y : RowT 9 → ℝ} {q : RowT 9} : q ∈ zset univ y ↔ y q = 0 := by
  rw [mem_zset]; exact ⟨And.right, fun h => ⟨mem_univ q, h⟩⟩

/-- The trace of a point. -/
def tr (x a : Array Int) : Mask := zeros a (tightRows x) 0 ⟨0, 0, 0⟩

theorem Tight.trace (h : Tight x (tightOf x) P ws) (a : Array Int) :
    (tr x a).toSet = posOf P ws (zset univ (vecOf 9 a)) := by
  ext p
  have hlen : (tightRows x).length ≤ 192 := by rw [rows_length]; exact h.size
  have hL : Lists (fun a p => loc P ws (vecOf 9 a) p) pos (tightRows x) 0 := by
    intro n r hr b
    have hn : n < (tightRows x).length := (List.getElem?_eq_some_iff.1 hr).1
    have hn' : n < ((tightOf x).map Code.row).size := by simpa [tightRows] using hn
    have h1 := h.model.row n hn' b
    have h2 : ((tightOf x).map Code.row).getD n default = r := by
      rw [getD_lt _ _ hn']
      have := (List.getElem?_eq_some_iff.1 hr).2
      rw [← this]; simp [tightRows]
    rw [h2] at h1
    rw [zero_add]; exact h1
  have hz := has_zeros a (tightRows x) 0 ⟨0, 0, 0⟩ hL (by omega) p p.isLt
  rw [mem_posOf, mem_zero, mem_toSet, tr, hz, has_empty, pos_eq, h.mem, ← rows_length]
  constructor
  · rintro (h1 | ⟨-, h1, h2⟩)
    · exact absurd h1 (by simp)
    · have hp : p ∈ P := (h.mem p).2 (by rw [← rows_length]; omega)
      rw [loc_mem hp] at h2
      exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [loc_mem ((h.mem p).2 (by rw [← rows_length]; exact h1))]; exact h2

theorem exists_vec {y : RowT 9 → ℝ} (hy : y ∈ En 9) : ∃ X : V37, ∀ q, rowF q X = y q := by
  rw [← lam_range] at hy
  obtain ⟨X, rfl⟩ := hy
  exact ⟨X, fun q => rfl⟩

theorem Tight.flat (h : Tight x (tightOf x) P ws) (a : Array Int) :
    IsFlat (rowVecs (tightRows x)) (tr x a) := by
  obtain ⟨X, hX⟩ := exists_vec (vecOf_mem 9 a)
  have key : ∀ p : Fin 192, (tr x a).has p.val = true ↔ p.val < (rowVecs (tightRows x)).size ∧
      fn ((rowVecs (tightRows x)).getD p.val #[]) X = 0 := by
    intro p
    rw [← mem_toSet, h.trace, mem_posOf, mem_zero, vecs_size, ← h.mem]
    exact and_congr_right fun hp => by rw [(h.vecs hp).1, hX]
  refine ⟨{X}, fun p hp => ?_⟩
  rw [key ⟨p, hp⟩]
  exact and_congr_right fun _ => by simp only [Set.mem_singleton_iff, forall_eq]

/-- Rows in a mask and vectors vanishing there. -/
theorem Tight.sol (h : Tight x (tightOf x) P ws) (m : Mask) (hm : m.toSet ⊆ P) :
    Sol (rowVecs (tightRows x)) {q | q < (rowVecs (tightRows x)).size ∧ m.has q = true} =
      SolA (m.toSet.image ws) := by
  ext X
  constructor
  · intro hX q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have h1 := hX p.val ⟨by rw [vecs_size]; exact (h.mem p).1 (hm hp), mem_toSet.1 hp⟩
    rwa [(h.vecs (hm hp)).1] at h1
  · intro hX q hq
    obtain ⟨hq, hq'⟩ := hq
    have hlt : q < 192 := hq.trans_le h.rows.le
    have hp : (⟨q, hlt⟩ : Fin 192) ∈ P := (h.mem _).2 (by rw [← vecs_size]; exact hq)
    have hm' : (⟨q, hlt⟩ : Fin 192) ∈ m.toSet := mem_toSet.2 hq'
    have h1 := mem_solA.1 hX (ws ⟨q, hlt⟩) (mem_image_of_mem ws hm')
    have h2 := (h.vecs hp).1
    simp only at h2
    rw [h2]; exact h1

theorem Tight.dim_ge (h : Tight x (tightOf x) P ws) {m : Mask} (hm : m.toSet ⊆ P) {k : ℕ}
    (hk : 0 < k) (hr : lowRank (rowVecs (tightRows x)) m k = true) :
    37 < k + Cone.dim (face (En 9) (m.toSet.image ws)) univ := by
  have h1 := lowRank_spec h.rows.size hk hr
  have h2 := sol_finrank (rowVecs (tightRows x))
    {q | q < (rowVecs (tightRows x)).size ∧ m.has q = true}
  rw [h.sol m hm, ← dim_face_sol] at h2
  omega

theorem Tight.dim_count (h : Tight x (tightOf x) P ws) {m : Mask} (hm : m.toSet ⊆ P) :
    37 ≤ m.count + Cone.dim (face (En 9) (m.toSet.image ws)) univ := by
  classical
  have h2 := sol_finrank (rowVecs (tightRows x))
    {q | q < (rowVecs (tightRows x)).size ∧ m.has q = true}
  have h1 : finrank ℝ (Submodule.span ℝ ((fun q => fn ((rowVecs (tightRows x)).getD q #[])) ''
      {q | q < (rowVecs (tightRows x)).size ∧ m.has q = true})) ≤ m.count := by
    have e : ((fun q => fn ((rowVecs (tightRows x)).getD q #[])) ''
        {q | q < (rowVecs (tightRows x)).size ∧ m.has q = true}) ⊆
        ((m.toSet.image fun p => fn ((rowVecs (tightRows x)).getD p.val #[]) :
          Finset (Dual ℝ V37)) : Set (Dual ℝ V37)) := by
      rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
      have hlt : q < 192 := lt_of_lt_of_le hq h.rows.le
      exact mem_coe.2 (mem_image.2 ⟨⟨q, hlt⟩, mem_toSet.2 hq', rfl⟩)
    refine (Submodule.finrank_mono (Submodule.span_mono e)).trans
      ((finrank_span_finset_le_card _).trans ?_)
    rw [count_eq]; exact card_image_le
  rw [h.sol m hm, ← dim_face_sol] at h2
  omega

theorem Tight.dim_le (h : Tight x (tightOf x) P ws) {m : Mask} (hm : m.toSet ⊆ P) {k : ℕ}
    (hr : highRank (rowVecs (tightRows x)) m k = true) :
    k + Cone.dim (face (En 9) (m.toSet.image ws)) univ ≤ 37 := by
  have h1 := highRank_spec h.rows.size hr
  rw [h.sol m hm, ← dim_face_sol] at h1
  omega

theorem Tight.all (h : Tight x (tightOf x) P ws) :
    (firstMask (tightRows x).length).toSet = P := by
  have := h.first
  rwa [Array.size_map, ← rows_length] at this

end

end NineSites.Topo
