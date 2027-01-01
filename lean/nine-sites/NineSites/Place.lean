import NineSites.TraverseSound
import NineSites.CoordSound
import NineSites.Match
import NineSites.Metric
import NineSites.Removal

set_option autoImplicit false

/-!
# Rows by position, and relabelings with signs

`loc` lists the values of selected rows. It turns the tangent cone of a point into a cone whose
rows are the first positions among 192.
-/
namespace NineSites.Topo
open Finset Module NineSites.Cone

section
variable {J : Type} [Fintype J] [DecidableEq J]

def loc (P : Finset (Fin 192)) (ws : Fin 192 → J) : (J → ℝ) →ₗ[ℝ] (Fin 192 → ℝ) where
  toFun := fun y p => if p ∈ P then y (ws p) else 0
  map_add' := fun x y => by funext p; by_cases h : p ∈ P <;> simp [h]
  map_smul' := fun c x => by funext p; by_cases h : p ∈ P <;> simp [h]

variable {P : Finset (Fin 192)} {ws : Fin 192 → J} {E : Submodule ℝ (J → ℝ)}

omit [Fintype J] [DecidableEq J] in
theorem loc_mem {y : J → ℝ} {p : Fin 192} (h : p ∈ P) : loc P ws y p = y (ws p) := ite_eq_left h

omit [Fintype J] [DecidableEq J] in
theorem mem_zset_loc {y : J → ℝ} {p : Fin 192} : p ∈ zset P (loc P ws y) ↔ p ∈ P ∧ y (ws p) = 0 := by
  rw [mem_zset]; exact and_congr_right fun h => by rw [loc_mem h]

omit [Fintype J] in
theorem ray_loc {y : J → ℝ} (h : Cone.Ray E (P.image ws) y) :
    Cone.Ray (E.map (loc P ws)) P (loc P ws y) := by
  refine ⟨Submodule.mem_map_of_mem h.mem, fun p hp => ?_, ?_, ?_⟩
  · rw [loc_mem hp]; exact h.nonneg _ (mem_image_of_mem _ hp)
  · obtain ⟨j, hj, hne⟩ := h.ne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
    exact ⟨p, hp, by rw [loc_mem hp]; exact hne⟩
  · rintro _ ⟨z, hz, rfl⟩ h0
    obtain ⟨a, ha⟩ := h.ray z hz fun j hj h1 => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
      have := h0 p hp (by rw [loc_mem hp]; exact h1)
      rwa [loc_mem hp] at this
    exact ⟨a, fun p hp => by rw [loc_mem hp, loc_mem hp]; exact ha _ (mem_image_of_mem _ hp)⟩

omit [Fintype J] in
theorem dim_loc : Cone.dim (E.map (loc P ws)) P ≤ Cone.dim E (P.image ws) := by
  let g : (P.image ws → ℝ) →ₗ[ℝ] (P → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun p => ⟨ws p.val, mem_image_of_mem _ p.2⟩
  have e : (E.map (loc P ws)).map (res P) = (E.map (res (P.image ws))).map g := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext y p
    exact loc_mem p.2
  rw [Cone.dim, e]
  exact Submodule.finrank_map_le _ _

end

/-! ### Relabelings -/

open NineSites.Met NineSites.Mom

theorem Signed.lt {s : Signed} (h : s.ok = true) (i : Fin 9) : s.at i < 9 := by
  unfold Signed.ok at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact of_decide_eq_true (h.1 i (List.mem_range.2 i.isLt))

/-- The map of sites. -/
def Signed.map (s : Signed) (h : s.ok = true) (i : Fin 9) : Fin 9 := ⟨s.at i, s.lt h i⟩

/-- The signs. -/
def Signed.sgn (s : Signed) (i : Fin 9) : Bool := s.sign i

theorem Signed.bij {s : Signed} (h : s.ok = true) : Function.Bijective (s.map h) := by
  refine Finite.surjective_iff_bijective.1 fun k => ?_
  have h' := h
  unfold Signed.ok at h'
  rw [Bool.and_eq_true] at h'
  obtain ⟨i, hi, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h'.2 k (List.mem_range.2 k.isLt))
  exact ⟨⟨i, List.mem_range.1 hi⟩, Fin.ext (show s.at i = k.val by simpa using e)⟩

theorem place_eq (i j : Fin 9) (x : Array Int) : matOf 9 x i j = (x.getD (place i j) 0 : ℝ) := by
  unfold matOf place
  by_cases h : i = j
  · subst h; simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [ite_eq_right h, ite_eq_right h']
    by_cases h2 : i < j
    · rw [ite_eq_left h2, ite_eq_left (show i.val < j.val from h2)]
    · rw [ite_eq_right h2, ite_eq_right (show ¬ i.val < j.val from h2)]

theorem pair_get : ∀ i j : Fin 9, i < j → pairList[entry i j - 1]? = some (i.val, j.val) := by
  decide +kernel

theorem entry_pos (i j : ℕ) : 1 ≤ entry i j := by unfold entry; omega

theorem entry_lt : ∀ i j : Fin 9, i < j → entry i j < 37 := by decide +kernel

theorem cast_flip (b : Bool) (v : ℤ) : ((flip b v : ℤ) : ℝ) = sg b * v := by
  cases b <;> simp [flip, sg]

theorem pulled_eq (x : Array Int) (s : Signed) : pulled x s = (x.getD 0 0 :: pairList.map fun p =>
    flip (s.sign p.1 != s.sign p.2) (x.getD (place (s.at p.1) (s.at p.2)) 0)).toArray := by
  have key : ∀ (l : List (ℕ × ℕ)) (a : Array Int) (f : ℕ × ℕ → ℤ),
      l.foldl (fun a p => a.push (f p)) a = a ++ (l.map f).toArray := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih => intro a f; rw [List.foldl_cons, ih]; apply Array.ext'; simp
  unfold pulled pairArray
  rw [← Array.foldl_toList, List.toList_toArray, key pairList _ fun p =>
    flip (s.sign p.1 != s.sign p.2) (x.getD (place (s.at p.1) (s.at p.2)) 0)]
  apply Array.ext'; simp

theorem pulled_zero (x : Array Int) (s : Signed) : (pulled x s).getD 0 0 = x.getD 0 0 := by
  rw [pulled_eq]; rfl

theorem pulled_mat (x : Array Int) {s : Signed} (h : s.ok = true) :
    matOf 9 (pulled x s) = pull s.sgn (s.map h) (matOf 9 x) := by
  have hlt : ∀ i j : Fin 9, i < j → matOf 9 (pulled x s) i j = pull s.sgn (s.map h) (matOf 9 x) i j := by
    intro i j hij
    have h1 : (pulled x s).getD (entry i j) 0 =
        flip (s.sign i != s.sign j) (x.getD (place (s.at i) (s.at j)) 0) := by
      have h2 := pair_get i j hij
      have h3 := entry_pos i j
      obtain ⟨n, hn⟩ : ∃ n, entry i.val j.val = n + 1 := ⟨entry i j - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel] at h2
      rw [hn, pulled_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
        List.getElem?_map, h2]
      rfl
    unfold pull
    rw [place_eq (s.map h i) (s.map h j)]
    unfold matOf
    rw [ite_eq_right hij.ne, ite_eq_left hij, h1, cast_flip]
    have : ((s.sign i != s.sign j)) = xor (s.sgn i) (s.sgn j) := by
      unfold Signed.sgn; cases s.sign i <;> cases s.sign j <;> rfl
    rw [this, sg_xor]; rfl
  funext i j
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact hlt i j h1
  · subst h1
    rw [(matOf_mat 9 _).diag, ((matOf_mat 9 x).pull _ _).diag, pulled_zero]
  · rw [(matOf_mat 9 _).symm, ((matOf_mat 9 x).pull _ _).symm]; exact hlt j i h1

theorem pulled_vec (x : Array Int) {s : Signed} (h : s.ok = true) :
    vecOf 9 (pulled x s) = slack (x.getD 0 0 : ℝ) (pull s.sgn (s.map h) (matOf 9 x)) := by
  unfold vecOf; rw [pulled_zero, pulled_mat x h]

/-- A relabeling with signs takes rays to rays. -/
theorem ray_pull {t : ℝ} {r : Fin 9 → Fin 9 → ℝ} (hm : Mat t r)
    (hr : Cone.Ray (En 9) univ (slack t r)) (σ : Fin 9 → Bool) {π : Fin 9 → Fin 9}
    (hπ : Function.Bijective π) : Cone.Ray (En 9) univ (slack t (pull σ π r)) := by
  obtain ⟨h1, h2, h3⟩ := (ray_iff (by norm_num) hm).1 hr
  refine (ray_iff (by norm_num) (hm.pull σ π)).2 ⟨h1, Nn.pull h2 σ π, ?_⟩
  let e := Equiv.ofBijective π hπ
  have e1 : ∀ i, π (e.symm i) = i := fun i => e.apply_symm_apply i
  have h4 : pull (fun i => σ (e.symm i)) e.symm (pull σ π r) = r := by
    rw [pull_pull]
    funext i j
    simp only [pull, Function.comp, e1, Bool.xor_self]
    simp [sg]
  refine Full.of_pull (σ := fun i => σ (e.symm i)) (π := e.symm) e.symm.surjective ?_
  rw [h4]; exact h3

/-! ### Rows of nine sites -/

theorem mem_codes (q : Code) : q ∈ codes ↔ q.i < q.j ∧ q.j < q.k ∧ q.k < 9 := by
  obtain ⟨i, j, k, b, c⟩ := q
  simp only [codes, List.mem_flatMap, List.mem_range, List.mem_cons, Code.mk.injEq, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨k', hk, j', hj, i', hi, h⟩
    rcases h with h | h | h | h <;> obtain ⟨rfl, rfl, rfl, -⟩ := h <;> exact ⟨hi, hj, hk⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨k, h3, j, h2, i, h1, ?_⟩
    cases b <;> cases c <;> simp

def codeOf (q : RowT 9) : Code := ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2⟩

theorem codeOf_mem (q : RowT 9) : codeOf q ∈ codes :=
  (mem_codes _).2 ⟨q.2.1, q.2.2, q.1.2.2.1.isLt⟩

theorem codeOf_row (q : RowT 9) : (codeOf q).row = enc q := rfl

theorem exists_code {c : Code} (h : c ∈ codes) : ∃ q : RowT 9, codeOf q = c := by
  obtain ⟨h1, h2, h3⟩ := (mem_codes c).1 h
  exact ⟨⟨(⟨c.i, by omega⟩, ⟨c.j, by omega⟩, ⟨c.k, by omega⟩, c.b, c.c), h1, h2⟩, rfl⟩

theorem codeOf_inj {p q : RowT 9} (h : codeOf p = codeOf q) : p = q := by
  simp only [codeOf, Code.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Prod.ext (Fin.ext h3)
    (Prod.ext h4 h5))))

/-- A matrix as a function of the positions. -/
theorem exists_line {t : ℝ} {r : Fin 9 → Fin 9 → ℝ} (h : Mat t r) :
    ∃ R : ℕ → ℝ, R 0 = t ∧ ∀ i j, r i j = R (place i j) := by
  let R : ℕ → ℝ := fun n => match n with
    | 0 => t
    | n + 1 => match pairList[n]? with
      | some (i, j) => r (Fin.ofNat 9 i) (Fin.ofNat 9 j)
      | none => 0
  have hlt : ∀ i j : Fin 9, i < j → r i j = R (entry i j) := by
    intro i j hij
    have h2 := pair_get i j hij
    have h3 := entry_pos i j
    obtain ⟨n, hn⟩ : ∃ n, entry i.val j.val = n + 1 := ⟨entry i j - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel] at h2
    rw [hn]
    show _ = match pairList[n]? with
      | some (i, j) => r (Fin.ofNat 9 i) (Fin.ofNat 9 j)
      | none => 0
    rw [h2]
    simp
  refine ⟨R, rfl, fun i j => ?_⟩
  unfold place
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [ite_eq_right (fun e => h1.ne (Fin.ext e)), ite_eq_left (show i.val < j.val from h1)]
    exact hlt i j h1
  · subst h1; rw [ite_eq_left rfl]; exact h.diag i
  · rw [ite_eq_right (fun e => h1.ne' (Fin.ext e)), ite_eq_right (show ¬ i.val < j.val from h1.asymm),
      h.symm]
    exact hlt j i h1

theorem slack_line {t : ℝ} {r : Fin 9 → Fin 9 → ℝ} {R : ℕ → ℝ} (h : ∀ i j, r i j = R (place i j))
    (q : RowT 9) : slack t r q = t + sg (codeOf q).row.b * R (codeOf q).row.p +
      sg (codeOf q).row.c * R (codeOf q).row.q +
      sg ((codeOf q).row.b != (codeOf q).row.c) * R (codeOf q).row.s := by
  obtain ⟨⟨i, j, k, b, c⟩, h1, h2⟩ := q
  have h3 : i < k := lt_trans h1 h2
  simp only at h1 h2 h3
  have e : ∀ {a b : Fin 9}, a < b → place a b = entry a b := fun {a b} hab => by
    unfold place
    rw [ite_eq_right (fun e => hab.ne (Fin.ext e)), ite_eq_left (show a.val < b.val from hab)]
  show rho t r i j k false b c = _
  simp only [rho, codeOf, Code.row, h, e h1, e h2, e h3]
  cases b <;> cases c <;> simp [sg]

theorem sameTerms_sum {a b c a' b' c' : ℕ × Bool} (h : sameTerms a b c a' b' c' = true) (R : ℕ → ℝ) :
    sg a.2 * R a.1 + sg b.2 * R b.1 + sg c.2 * R c.1 =
      sg a'.2 * R a'.1 + sg b'.2 * R b'.1 + sg c'.2 * R c'.1 := by
  simp only [sameTerms, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> ring

/-- A checked entry of a row table. -/
theorem sameRow_spec {s : Signed} (hs : s.ok = true) {q q' : RowT 9}
    (h : sameRow s (codeOf q) (codeOf q').row = true) {t : ℝ} {r : Fin 9 → Fin 9 → ℝ} (hr : Mat t r) :
    slack t (pull s.sgn (s.map hs) r) q = slack t r q' := by
  obtain ⟨R, _, hR⟩ := exists_line hr
  rw [slack_line hR q', add_assoc, add_assoc, ← add_assoc (sg _ * _)]
  have := sameTerms_sum h R
  simp only at this
  rw [← this]
  obtain ⟨⟨i, j, k, b, c⟩, h1, h2⟩ := q
  show rho t (pull s.sgn (s.map hs) r) i j k false b c = _
  have e : ∀ a b : Bool, sg (a != b) = sg a * sg b := fun a b => by
    cases a <;> cases b <;> simp [sg]
  simp only [rho, pull, hR, e]
  simp only [codeOf, Signed.sgn, Signed.map]
  simp only [sg, Bool.false_eq_true, if_false]
  ring

end NineSites.Topo
