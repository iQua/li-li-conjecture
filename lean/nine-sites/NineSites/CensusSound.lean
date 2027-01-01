import NineSites.Census
import NineSites.Complete

set_option autoImplicit false

/-! # Soundness of the counts -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-! ### Rays with the same zero set -/

theorem ray_eq {t s : ℝ} {r h : Fin 9 → Fin 9 → ℝ} (hr : Mat t r) (hh : Mat s h)
    (h1 : Cone.Ray (En 9) univ (slack t r)) (h2 : Cone.Ray (En 9) univ (slack s h))
    (e : zset univ (slack s h) = zset univ (slack t r)) :
    ∃ c : ℝ, 0 < c ∧ s = c * t ∧ ∀ i j, h i j = c * r i j := by
  obtain ⟨c, hc⟩ := h1.ray (slack s h) h2.mem fun q _ h0 => mem_zero.1 (e ▸ mem_zero.2 h0)
  have h0 : slack (s - c * t) (fun i j => h i j - c * r i j) = 0 := by
    funext q
    have := hc q (mem_univ _)
    simp only [slack, rho] at this ⊢
    show _ = (0 : ℝ)
    linear_combination this
  obtain ⟨h3, h4⟩ := slack_inj (by norm_num) ⟨fun i j => by rw [hh.symm i j, hr.symm i j],
    fun i => by rw [hh.diag, hr.diag]⟩ h0
  have h3 : s = c * t := sub_eq_zero.1 h3
  refine ⟨c, ?_, h3, fun i j => sub_eq_zero.1 (h4 i j)⟩
  have ht := ((ray_iff (by norm_num) hr).1 h1).1
  have hs := ((ray_iff (by norm_num) hh).1 h2).1
  rw [h3] at hs
  exact (pos_iff_pos_of_mul_pos hs).2 ht

theorem zset_smul {t s c : ℝ} {r h : Fin 9 → Fin 9 → ℝ} (hc : c ≠ 0) (h1 : s = c * t)
    (h2 : ∀ i j, h i j = c * r i j) : zset univ (slack s h) = zset univ (slack t r) := by
  have e : h = fun i j => c * r i j := funext fun i => funext fun j => h2 i j
  ext q
  rw [mem_zero, mem_zero, h1, e, slack_smul]
  simp [hc]

theorem place_lt : ∀ i j : Fin 9, place i j < 37 := by decide +kernel

/-! ### Cuts -/

/-- The cut with signs given by a list. -/
def cutOf (l : List Bool) : Array Int := pulled (Array.replicate 37 1) (cutSigned l)

theorem cutPoints_eq : cutPoints = (patterns 8).map cutOf := rfl

theorem cutOf_zero (l : List Bool) : (cutOf l).getD 0 0 = 1 := by
  unfold cutOf; rw [pulled_zero]; rfl

theorem cutOf_vec (l : List Bool) :
    vecOf 9 (cutOf l) = slack 1 (pull (cutSigned l).sgn ((cutSigned l).map (cutSigned_ok l)) oneM) := by
  unfold cutOf; rw [pulled_vec _ (cutSigned_ok l), ones_mat]; simp

theorem cutOf_ray (l : List Bool) : Cone.Ray (En 9) univ (vecOf 9 (cutOf l)) := by
  rw [cutOf_vec]; exact ray_pull oneM_mat one_ray _ (Signed.bij _)

theorem cutPoints_spec {a : Array Int} (h : a ∈ cutPoints) :
    a.getD 0 0 = 1 ∧ Cone.Ray (En 9) univ (vecOf 9 a) := by
  rw [cutPoints_eq] at h
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
  exact ⟨cutOf_zero l, cutOf_ray l⟩

section
variable {x a : Array Int}

theorem same_spec (hx : Cone.Ray (En 9) univ (vecOf 9 x)) (ha : Cone.Ray (En 9) univ (vecOf 9 a))
    (h1 : a.getD 0 0 = 1) : same x a = true ↔ zset univ (vecOf 9 x) = zset univ (vecOf 9 a) := by
  have h1' : (a.getD 0 0 : ℝ) = 1 := by rw [h1]; norm_num
  constructor
  · intro h
    have h2 : ∀ p < 37, (x.getD p 0 : ℝ) = (x.getD 0 0 : ℝ) * (a.getD p 0 : ℝ) := fun p hp => by
      have := List.all_eq_true.1 h p (List.mem_range.2 hp)
      exact_mod_cast eq_of_beq this
    have h3 := ((ray_iff (by norm_num) (matOf_mat 9 x)).1 hx).1
    exact zset_smul h3.ne' (by rw [h1', mul_one]) fun i j => by
      rw [place_eq, place_eq]; exact h2 _ (place_lt i j)
  · intro h
    obtain ⟨c, -, h2, h3⟩ := ray_eq (matOf_mat 9 a) (matOf_mat 9 x) ha hx h
    rw [h1', mul_one] at h2
    refine List.all_eq_true.2 fun p hp => beq_iff_eq.2 ?_
    have hp := List.mem_range.1 hp
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · rw [h1, mul_one]
    · obtain ⟨i, j, -, e⟩ := place_cover ⟨p - 1, by omega⟩
      have h4 := h3 i j
      rw [place_eq, place_eq, e, ← h2] at h4
      have e' : p - 1 + 1 = p := by omega
      simp only [e'] at h4
      exact_mod_cast h4

/-! ### Vectors on which the common rows vanish -/

/-- The rows that vanish at both points. -/
def commonRows (x a : Array Int) : List Row := (tightRows x).filter fun r => ev a r == 0

theorem mem_tightRows {r : Row} : r ∈ tightRows x ↔ ∃ q ∈ zset univ (vecOf 9 x), (codeOf q).row = r := by
  have h : ∀ q, ev x (codeOf q).row = 0 ↔ q ∈ zset univ (vecOf 9 x) := fun q => by
    rw [mem_zero, ← ev_enc, codeOf_row]; exact_mod_cast Iff.rfl
  simp only [tightRows, List.map_toArray, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    obtain ⟨q, rfl⟩ := exists_code h1
    exact ⟨q, (h q).1 h2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨codeOf q, ⟨codeOf_mem q, (h q).2 hq⟩, rfl⟩

theorem mem_commonRows {r : Row} : r ∈ commonRows x a ↔
    ∃ q ∈ zset univ (vecOf 9 x) ∩ zset univ (vecOf 9 a), (codeOf q).row = r := by
  have h : ∀ q, ev a (codeOf q).row = 0 ↔ q ∈ zset univ (vecOf 9 a) := fun q => by
    rw [mem_zero, ← ev_enc, codeOf_row]; exact_mod_cast Iff.rfl
  rw [commonRows, List.mem_filter, mem_tightRows, beq_iff_eq]
  constructor
  · rintro ⟨⟨q, h1, rfl⟩, h2⟩; exact ⟨q, mem_inter.2 ⟨h1, (h q).1 h2⟩, rfl⟩
  · rintro ⟨q, h1, rfl⟩
    exact ⟨⟨q, (mem_inter.1 h1).1, rfl⟩, (h q).2 (mem_inter.1 h1).2⟩

theorem rowVecs_get {L : List Row} {q : ℕ} (hq : q < (rowVecs L).size) :
    ∃ r ∈ L, (rowVecs L).getD q #[] = r.vec := by
  have h : q < L.length := by simpa [rowVecs] using hq
  exact ⟨L[q], List.getElem_mem h, by rw [getD_lt _ _ hq]; simp [rowVecs]⟩

theorem rowVecs_mem {L : List Row} {r : Row} (hr : r ∈ L) :
    ∃ q < (rowVecs L).size, (rowVecs L).getD q #[] = r.vec := by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hr
  have h : q < (rowVecs L).size := by simpa [rowVecs] using hq
  exact ⟨q, h, by rw [getD_lt _ _ h]; simp [rowVecs]⟩

variable {A : Finset (RowT 9)} {L : List Row}

theorem rowVecs_size (hL : ∀ r ∈ L, ∃ q ∈ A, (codeOf q).row = r) :
    ∀ q, q < (rowVecs L).size → ((rowVecs L).getD q #[]).size = 37 := fun q hq => by
  obtain ⟨r, hr, e⟩ := rowVecs_get hq
  obtain ⟨q, -, rfl⟩ := hL r hr
  rw [e]; exact (rowF_spec q fun _ => 0).1

theorem solA_le (hL : ∀ r ∈ L, ∃ q ∈ A, (codeOf q).row = r) {Q : Set ℕ}
    (hQ : ∀ q ∈ Q, q < (rowVecs L).size) : SolA A ≤ Sol (rowVecs L) Q := by
  intro X hX q hq
  obtain ⟨r, hr, e⟩ := rowVecs_get (hQ q hq)
  obtain ⟨q', hq', rfl⟩ := hL r hr
  rw [e]; exact hX q' hq'

theorem le_solA (hL : ∀ q ∈ A, (codeOf q).row ∈ L) {Q : Set ℕ}
    (hQ : ∀ q, q < (rowVecs L).size → q ∈ Q) : Sol (rowVecs L) Q ≤ SolA A := by
  intro X hX q hq
  obtain ⟨p, hp, e⟩ := rowVecs_mem (hL q hq)
  have := hX p (hQ p hp)
  rw [e] at this
  exact this

/-- Few rows leave a face of dimension at least three. -/
theorem dim_of_count (hL : ∀ q ∈ A, (codeOf q).row ∈ L) :
    37 ≤ L.length + Cone.dim (face (En 9) A) univ := by
  classical
  have h1 := sol_finrank (rowVecs L) {q | q < (rowVecs L).size}
  have h2 := Submodule.finrank_mono (le_solA hL (Q := {q | q < (rowVecs L).size}) fun q hq => hq)
  rw [← dim_face_sol] at h2
  have h3 : finrank ℝ (Submodule.span ℝ ((fun q => fn ((rowVecs L).getD q #[])) ''
      {q | q < (rowVecs L).size})) ≤ L.length := by
    have e : ((fun q => fn ((rowVecs L).getD q #[])) '' {q | q < (rowVecs L).size}) =
        (((range (rowVecs L).size).image fun q => fn ((rowVecs L).getD q #[]) :
          Finset (Dual ℝ V37)) : Set (Dual ℝ V37)) := by
      ext f; simp
    rw [e]
    refine (finrank_span_finset_le_card _).trans (card_image_le.trans ?_)
    simp [rowVecs]
  omega

theorem dim_of_high (hL : ∀ r ∈ L, ∃ q ∈ A, (codeOf q).row = r) {m : Mask} {k : ℕ}
    (h : highRank (rowVecs L) m k = true) : Cone.dim (face (En 9) A) univ + k ≤ 37 := by
  have h1 := highRank_spec (rowVecs_size hL) h
  have h2 := Submodule.finrank_mono (solA_le hL
    (Q := {q | q < (rowVecs L).size ∧ m.has q = true}) fun q hq => hq.1)
  rw [← dim_face_sol] at h2
  omega

theorem dim_of_low (hL : ∀ r ∈ L, ∃ q ∈ A, (codeOf q).row = r) (hL' : ∀ q ∈ A, (codeOf q).row ∈ L)
    (hlen : L.length ≤ 192) {k : ℕ} (hk : 0 < k)
    (h : lowRank (rowVecs L) (firstMask (rowVecs L).size) k = true) :
    37 < k + Cone.dim (face (En 9) A) univ := by
  have h1 := lowRank_spec (rowVecs_size hL) hk h
  have h2 := sol_finrank (rowVecs L)
    {q | q < (rowVecs L).size ∧ (firstMask (rowVecs L).size).has q = true}
  have h4 : (rowVecs L).size ≤ 192 := by simpa [rowVecs] using hlen
  have h3 := Submodule.finrank_mono (le_solA hL'
    (Q := {q | q < (rowVecs L).size ∧ (firstMask (rowVecs L).size).has q = true}) fun q hq =>
      ⟨hq, (has_firstMask _ h4 _ (hq.trans_le h4)).2 hq⟩)
  rw [← dim_face_sol] at h3
  omega

theorem two_le_dim {x y : RowT 9 → ℝ} (hx : Cone.Ray (En 9) univ x) (hy : Cone.Ray (En 9) univ y)
    (hne : zset univ y ≠ zset univ x) :
    2 ≤ Cone.dim (face (En 9) (zset univ x ∩ zset univ y)) univ := by
  have hli := pair_independent hx.ne (hy.not_mul hne)
  have h1 : Submodule.span ℝ (Set.range ![res univ x, res univ y]) ≤
      (face (En 9) (zset univ x ∩ zset univ y)).map (res univ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.mem_map_of_mem (mem_face_left hx.mem)
    · exact Submodule.mem_map_of_mem (mem_face_right hy.mem)
  have h2 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h2
  exact h2.symm.le.trans (Submodule.finrank_mono h1)

/-! ### The cuts joined to a point -/

theorem near_spec (hx : Cone.Ray (En 9) univ (vecOf 9 x)) (ha : a ∈ cutPoints)
    {hot : List (Mask × Array Int)} (hhot : ∀ p ∈ hot, p.2 ∈ cutPoints) {m : Mask} {b : Bool}
    (h : near x (tightRows x) hot m a = some b) :
    b = true ↔ Nbr (En 9) univ (vecOf 9 x) (vecOf 9 a) := by
  obtain ⟨ha0, har⟩ := cutPoints_spec ha
  have hc1 : ∀ r ∈ commonRows x a, _ := fun r hr => mem_commonRows.1 hr
  have hc2 : ∀ q ∈ zset univ (vecOf 9 x) ∩ zset univ (vecOf 9 a), (codeOf q).row ∈ commonRows x a :=
    fun q hq => mem_commonRows.2 ⟨q, hq, rfl⟩
  have ec : ((tightRows x).filter fun r => ev a r == 0) = commonRows x a := rfl
  unfold near at h
  simp only [ec] at h
  split at h
  · -- few rows
    rename_i h1
    have h2 := dim_of_count hc2
    obtain rfl := Option.some.inj h
    refine iff_of_false (by simp) fun hn => ?_
    have := hn.2
    omega
  split at h
  · -- the same ray
    rename_i h1
    obtain rfl := Option.some.inj h
    exact iff_of_false (by simp) fun hn => hn.1 ((same_spec hx har ha0).1 h1).symm
  rename_i hsame
  have hne : zset univ (vecOf 9 a) ≠ zset univ (vecOf 9 x) := fun e =>
    hsame ((same_spec hx har ha0).2 e.symm)
  split at h
  · -- a third cut in the face
    rename_i h1
    obtain rfl := Option.some.inj h
    refine iff_of_false (by simp) fun hn => ?_
    unfold between at h1
    split at h1
    · rename_i p hp
      obtain ⟨hp0, hpr⟩ := cutPoints_spec (hhot p (List.mem_of_find?_eq_some hp))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      obtain ⟨⟨h2, h3⟩, h4⟩ := h1
      have h5 := hn.third hx har hpr (fun q hq => by
        have h6 := beq_iff_eq.1 (List.all_eq_true.1 h4 _ (hc2 q hq))
        rw [mem_zero, ← ev_enc, ← codeOf_row, h6]; norm_num) fun e => by
          rw [(same_spec hx hpr hp0).2 e.symm] at h3; exact absurd h3 (by simp)
      rw [(same_spec hpr har ha0).2 h5] at h2
      exact absurd h2 (by simp)
    · exact absurd h1 (by simp)
  split at h
  · -- high rank
    rename_i h1
    obtain rfl := Option.some.inj h
    refine iff_of_true rfl ⟨hne, le_antisymm ?_ (two_le_dim hx har hne)⟩
    have := dim_of_high (A := zset univ (vecOf 9 x) ∩ zset univ (vecOf 9 a))
      (fun r hr => hc1 r (List.mem_reverse.1 (List.mem_of_mem_take hr))) h1
    omega
  split at h
  · -- low rank
    rename_i h1
    obtain rfl := Option.some.inj h
    refine iff_of_false (by simp) fun hn => ?_
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    have e : (commonRows x a).reverse.take 192 = (commonRows x a).reverse :=
      List.take_of_length_le (by simpa using h1.1)
    rw [e] at h1
    have := dim_of_low (A := zset univ (vecOf 9 x) ∩ zset univ (vecOf 9 a))
      (fun r hr => hc1 r (List.mem_reverse.1 hr)) (fun q hq => List.mem_reverse.2 (hc2 q hq))
      (by simpa using h1.1) (by norm_num) h1.2
    have := hn.2
    omega
  · exact absurd h (by simp)

end

/-! ### Sums over signs -/

theorem sum_patterns : ∀ (n : ℕ) (g : List Bool → ℕ),
    ((patterns n).map g).sum = ∑ f : Fin n → Bool, g (List.ofFn f)
  | 0, g => by simp [patterns]
  | n + 1, g => by
    have h1 : ((patterns (n + 1)).map g).sum =
        ((patterns n).map fun l => g (false :: l) + g (true :: l)).sum := by
      rw [patterns]
      induction patterns n with
      | nil => rfl
      | cons l L ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
        simp
    rw [h1, sum_patterns n, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
      sum_add_distrib, add_comm, Fintype.sum_bool]
    simp [Fin.consEquiv, List.ofFn_succ]

open Classical in
theorem nears_spec {x : Array Int} (hx : Cone.Ray (En 9) univ (vecOf 9 x))
    {hot : List (Mask × Array Int)} (hhot : ∀ p ∈ hot, p.2 ∈ cutPoints) :
    ∀ (l : List (Mask × Array Int)) (n : ℕ), (∀ p ∈ l, p.2 ∈ cutPoints) →
      nears x (tightRows x) hot l = some n →
      n = (l.map fun p => if Nbr (En 9) univ (vecOf 9 x) (vecOf 9 p.2) then 1 else 0).sum
  | [], n, _, h => by simpa [nears] using h.symm
  | (m, a) :: l, n, hl, h => by
    unfold nears at h
    split at h
    · exact absurd h (by simp)
    · rename_i b hb
      split at h
      · exact absurd h (by simp)
      · rename_i k hk
        obtain rfl := Option.some.inj h
        have h1 := near_spec hx (hl (m, a) (by simp)) hhot hb
        have h2 := nears_spec hx hhot l k (fun p hp => hl p (by simp [hp])) hk
        rw [List.map_cons, List.sum_cons, ← h2, add_comm]
        congr 1
        cases b
        · rw [ite_eq_right (fun e => absurd (h1.2 e) (by simp))]; rfl
        · rw [ite_eq_left (h1.1 rfl)]; rfl

open Classical in
theorem degree_spec {x : Array Int} (hx : Cone.Ray (En 9) univ (vecOf 9 x)) {n : ℕ}
    (h : degree x = some n) :
    n = #{f : Fin 8 → Bool | Nbr (En 9) univ (vecOf 9 x) (vecOf 9 (cutOf (List.ofFn f)))} := by
  unfold degree at h
  have hms : ∀ p ∈ cutPoints.map fun a => (zeros a (tightRows x) 0 ⟨0, 0, 0⟩, a), p.2 ∈ cutPoints := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact ha
  rw [nears_spec hx (fun p hp => hms p (List.mem_filter.1 hp).1) _ n hms h, List.map_map, cutPoints_eq,
    List.map_map, card_filter]
  exact sum_patterns 8 fun l => if Nbr (En 9) univ (vecOf 9 x) (vecOf 9 (cutOf l)) then 1 else 0

/-! ### The backtracking -/

section
variable {α : Type}

/-- Every step is allowed. -/
def Allowed (P : List α → α → Bool) : (k : ℕ) → List α → (Fin k → α) → Prop
  | 0, _, _ => True
  | k + 1, l, f => P l (f 0) = true ∧ Allowed P k (f 0 :: l) (Fin.tail f)

open Classical in
theorem extensions_spec [Fintype α] (P : List α → α → Bool) {A : List α}
    (hA : ∀ g : α → ℕ, (A.map g).sum = ∑ a, g a) : ∀ (k : ℕ) (l : List α),
    extensions P A k l = ∑ f : Fin k → α, if Allowed P k l f then 1 else 0
  | 0, l => by simp [extensions, Allowed]
  | k + 1, l => by
    have h1 : ∀ (B : List α) (n : ℕ), B.foldl (fun n a => if P l a then n + extensions P A k (a :: l)
        else n) n = n + (B.map fun a => if P l a then extensions P A k (a :: l) else 0).sum := by
      intro B
      induction B with
      | nil => simp
      | cons a B ih =>
        intro n
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        split <;> omega
    rw [extensions, h1, zero_add, hA, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    split
    · rename_i h
      rw [extensions_spec P hA k]
      refine sum_congr rfl fun f _ => ?_
      simp [Fin.consEquiv, Allowed, h]
    · rename_i h
      refine (sum_eq_zero fun f _ => ?_).symm
      simp [Fin.consEquiv, Allowed, h]

/-- The first `n` values of a function, the last one first. -/
def back (F : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => F n :: back F n

theorem back_length (F : ℕ → α) (n : ℕ) : (back F n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [back, List.length_cons, ih]

theorem allowed_back (P : List α → α → Bool) (F : ℕ → α) : ∀ k n : ℕ,
    Allowed P k (back F n) (fun i => F (n + i)) ↔ ∀ m, n ≤ m → m < n + k → P (back F m) (F m) = true
  | 0, n => ⟨fun _ m h1 h2 => by omega, fun _ => trivial⟩
  | k + 1, n => by
    have e : (Fin.tail fun i : Fin (k + 1) => F (n + i)) = fun i : Fin k => F (n + 1 + i) := by
      funext i; simp only [Fin.tail, Fin.val_succ]; congr 1; omega
    have h := allowed_back P F k (n + 1)
    rw [Allowed, e]
    refine (and_congr_right' h).trans ⟨fun h m h1 h2 => ?_, fun h => ⟨h n le_rfl (by omega), fun m h1 h2 =>
      h m (by omega) (by omega)⟩⟩
    rcases h1.eq_or_lt with rfl | h3
    · exact h.1
    · exact h.2 m h3 (by omega)

end

end NineSites.Topo
