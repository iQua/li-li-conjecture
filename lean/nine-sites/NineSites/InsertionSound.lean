import NineSites.Insertion
import NineSites.EnumSound

set_option autoImplicit false

/-!
# Soundness of the flexible insertion program

`Model` relates coordinate arrays to members of the subspace `E`. The first 37 entries of an
array determine the member.
-/
namespace NineSites.Topo
open Finset Module NineSites.Cone

variable {J : Type} [Fintype J] [DecidableEq J]

structure Model (E : Submodule ℝ (J → ℝ)) (rows : Array Row) (ws : ℕ → J) where
  val : Array Int → J → ℝ
  mem : ∀ x, val x ∈ E
  lin : ∀ (a b c : Array Int) (g h k : ℝ),
    (∀ i < 37, g * (c.getD i 0 : ℝ) = k * (a.getD i 0 : ℝ) + h * (b.getD i 0 : ℝ)) →
    ∀ j, g * val c j = k * val a j + h * val b j
  row : ∀ p < rows.size, ∀ x, ((ev x (rows.getD p default) : ℤ) : ℝ) = val x (ws p)

variable {E : Submodule ℝ (J → ℝ)} {rows : Array Row} {ws : ℕ → J}

omit [Fintype J] [DecidableEq J] in
theorem Model.congr (M : Model E rows ws) {a b : Array Int} (h : ∀ i < 37, a.getD i 0 = b.getD i 0) :
    M.val a = M.val b := by
  funext j
  have := M.lin b b a 1 0 1 (fun i hi => by rw [h i hi]; ring) j
  linarith

/-! ### Arithmetic of arrays -/

theorem euclid_eq (a b : ℕ) : euclid a b = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    unfold euclid
    by_cases h : b = 0
    · subst h; simp
    · rw [dite_eq_right h, ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero h)), Nat.gcd_comm a b,
        Nat.gcd_comm b (a % b)]
      exact (Nat.gcd_rec b a).symm

theorem gcdFrom_dvd (a : Array Int) : ∀ (n g : ℕ),
    ((gcdFrom a n g ∣ g) ∧ ∀ i < n, gcdFrom a n g ∣ (a.getD i 0).natAbs)
  | 0, g => ⟨dvd_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, g => by
    unfold gcdFrom
    by_cases h : g = 1
    · rw [ite_eq_left h]
      exact ⟨one_dvd _, fun _ _ => one_dvd _⟩
    · rw [ite_eq_right h, euclid_eq]
      obtain ⟨h1, h2⟩ := gcdFrom_dvd a n (Nat.gcd (a.getD n 0).natAbs g)
      refine ⟨h1.trans (Nat.gcd_dvd_right _ _), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1.trans (Nat.gcd_dvd_left _ _)

theorem getD_lt {α : Type} (a : Array α) (d : α) {i : ℕ} (h : i < a.size) : a.getD i d = a[i] := by
  simp [Array.getD, h]

theorem getD_ge {α : Type} (a : Array α) (d : α) {i : ℕ} (h : a.size ≤ i) : a.getD i d = d := by
  simp [Array.getD, h]

theorem join_spec (h k : ℤ) (a b : Array Int) (hs : a.size = b.size) :
    (join h k a b).size = a.size ∧ ∃ c : ℝ, 0 < c ∧ ∀ i,
      ((join h k a b).getD i 0 : ℝ) = c * (k * (a.getD i 0 : ℝ) + h * (b.getD i 0 : ℝ)) := by
  set e := Array.zipWith (fun x y => k * x + h * y) a b with he
  have hsz : e.size = a.size := by simp [he, hs]
  have hent : ∀ i, (e.getD i 0 : ℤ) = k * a.getD i 0 + h * b.getD i 0 := by
    intro i
    by_cases hi : i < a.size
    · rw [getD_lt _ _ (by omega), getD_lt _ _ hi, getD_lt _ _ (by omega)]
      simp [he]
    · rw [getD_ge _ _ (by omega), getD_ge _ _ (by omega), getD_ge _ _ (by omega)]; ring
  set g := gcdFrom e e.size 0 with hg
  have hj : join h k a b = if g ≤ 1 then e else e.map (· / (g : ℤ)) := rfl
  rw [hj]
  by_cases h1 : g ≤ 1
  · rw [ite_eq_left h1]
    refine ⟨hsz, 1, one_pos, fun i => ?_⟩
    rw [hent]; push_cast; ring
  · rw [ite_eq_right h1]
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    refine ⟨by simpa using hsz, 1 / g, one_div_pos.2 hg0, fun i => ?_⟩
    have h2 : (e.map (· / (g : ℤ))).getD i 0 = e.getD i 0 / (g : ℤ) := by
      by_cases hi : i < e.size
      · rw [getD_lt _ _ (by simpa using hi), getD_lt _ _ hi]; simp
      · rw [getD_ge _ _ (by simpa using hi), getD_ge _ _ (by omega)]; simp
    have h3 : (g : ℤ) ∣ e.getD i 0 := by
      by_cases hi : i < e.size
      · exact Int.natCast_dvd.2 ((gcdFrom_dvd e e.size 0).2 i hi)
      · rw [getD_ge _ _ (by omega)]; exact dvd_zero _
    have h4 : ((e.getD i 0 / (g : ℤ) : ℤ) : ℝ) = (e.getD i 0 : ℝ) / (g : ℝ) := by
      rw [Int.cast_div h3 (by exact_mod_cast hg0.ne')]; simp
    rw [h2, h4, hent]; push_cast; ring

/-! ### Descriptions -/

/-- The entry `v` describes the member `M.val v.y`. The rows in `D` are inserted, those in `ls`
are still to come. -/
structure Is (M : Model E rows ws) (D : Finset ℕ) (ls : Array ℕ) (v : R) : Prop where
  size : v.y.size = 37 + ls.size
  rest : ∀ i < ls.size, ((v.y.getD (37 + i) 0 : ℤ) : ℝ) = M.val v.y (ws (ls.getD i 0))
  nonneg : ∀ p ∈ D, 0 ≤ M.val v.y (ws p)
  ne : ∃ p ∈ D, M.val v.y (ws p) ≠ 0
  zero : ∀ p < 192, v.z.has p = true ↔ p ∈ D ∧ M.val v.y (ws p) = 0

/-- The rows in `D`. -/
def rowSet (ws : ℕ → J) (D : Finset ℕ) : Finset J := D.image ws

def vals (M : Model E rows ws) (l : List R) : Set (J → ℝ) := {a | ∃ v ∈ l, a = M.val v.y}

structure Fine (M : Model E rows ws) (D : Finset ℕ) (ls : Array ℕ) (l : List R) : Prop where
  real : ∀ v ∈ l, Is M D ls v
  covers : Covers E (rowSet ws D) (vals M l)

omit [Fintype J] in
theorem mem_zset_rowSet {D : Finset ℕ} {a : J → ℝ} {p : ℕ} (h : p ∈ D) :
    ws p ∈ zset (rowSet ws D) a ↔ a (ws p) = 0 := by
  rw [mem_zset]; exact ⟨And.right, fun h' => ⟨mem_image_of_mem ws h, h'⟩⟩

omit [Fintype J] in
theorem rowSet_forall {D : Finset ℕ} {P : J → Prop} :
    (∀ j ∈ rowSet ws D, P j) ↔ ∀ p ∈ D, P (ws p) := by simp [rowSet]

/-! ### Moving a column -/

theorem getD_swap {α : Type} (a : Array α) (d : α) (k n i : ℕ) (hn : n < a.size) :
    (a.swapIfInBounds k n).getD i d =
      if k < a.size then (if i = k then a.getD n d else if i = n then a.getD k d else a.getD i d)
      else a.getD i d := by
  by_cases hk : k < a.size
  · rw [ite_eq_left hk]
    have e : a.swapIfInBounds k n = a.swap k n := by simp [Array.swapIfInBounds, hk, hn]
    rw [e]
    by_cases hi : i < a.size
    · rw [getD_lt _ _ (by simpa using hi), Array.getElem_swap]
      rw [getD_lt _ _ hn, getD_lt _ _ hk, getD_lt _ _ hi]
    · rw [getD_ge _ _ (by simpa using hi), ite_eq_right (by omega), ite_eq_right (by omega),
        getD_ge _ _ (by omega)]
  · rw [ite_eq_right hk]
    simp [Array.swapIfInBounds, hk]

omit [Fintype J] [DecidableEq J] in
theorem Is.move {M : Model E rows ws} {D : Finset ℕ} {ls : Array ℕ} {v : R} {n : ℕ}
    (h : Is M D ls v) (hn : ls.size = n + 1) (k : ℕ) :
    Is M D (ls.swapIfInBounds k n) ⟨v.z, v.y.swapIfInBounds (37 + k) (37 + n)⟩ ∧
      M.val (v.y.swapIfInBounds (37 + k) (37 + n)) = M.val v.y := by
  have hs := h.size
  have hv : M.val (v.y.swapIfInBounds (37 + k) (37 + n)) = M.val v.y := M.congr fun i hi => by
    rw [getD_swap _ _ _ _ _ (by omega)]
    split_ifs <;> first | rfl | omega
  refine ⟨⟨?_, fun i hi => ?_, ?_, ?_, ?_⟩, hv⟩
  · simpa using hs
  · have hi : i < ls.size := by simpa using hi
    show ((v.y.swapIfInBounds (37 + k) (37 + n)).getD (37 + i) 0 : ℝ) =
      M.val (v.y.swapIfInBounds (37 + k) (37 + n)) _
    rw [hv, getD_swap _ _ _ _ _ (by omega), getD_swap _ _ _ _ _ (by omega)]
    by_cases hk : k < ls.size
    · rw [ite_eq_left (by omega), ite_eq_left hk]
      by_cases h1 : i = k
      · rw [ite_eq_left (by omega), ite_eq_left h1]; exact h.rest n (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right h1]
        by_cases h2 : i = n
        · rw [ite_eq_left (by omega), ite_eq_left h2]; exact h.rest k hk
        · rw [ite_eq_right (by omega), ite_eq_right h2]; exact h.rest i hi
    · rw [ite_eq_right (by omega), ite_eq_right hk]; exact h.rest i hi
  · show ∀ p ∈ D, 0 ≤ M.val (v.y.swapIfInBounds (37 + k) (37 + n)) _
    rw [hv]; exact h.nonneg
  · show ∃ p ∈ D, M.val (v.y.swapIfInBounds (37 + k) (37 + n)) _ ≠ 0
    rw [hv]; exact h.ne
  · show ∀ p < 192, v.z.has p = true ↔ p ∈ D ∧ M.val (v.y.swapIfInBounds (37 + k) (37 + n)) _ = 0
    rw [hv]; exact h.zero

omit [Fintype J] in
theorem Fine.move {M : Model E rows ws} {D : Finset ℕ} {ls : Array ℕ} {l : List R} {n : ℕ}
    (h : Fine M D ls l) (hn : ls.size = n + 1) (k : ℕ) :
    Fine M D (ls.swapIfInBounds k n)
      (l.map fun v => ⟨v.z, v.y.swapIfInBounds (37 + k) (37 + n)⟩) := by
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact ((h.real v hv).move hn k).1
  · convert h.covers using 1
    ext a
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      exact ⟨v, hv, ((h.real v hv).move hn k).2⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, ((h.real v hv).move hn k).2.symm⟩

/-! ### The lists built by one step -/

def lastOf (y : Array Int) : ℤ := y.getD (y.size - 1) 0

theorem split_spec (r : ℕ) : ∀ (l : List R) (s : Split),
    (∀ h b, (h, b) ∈ (split r l s).pos ↔ (h, b) ∈ s.pos ∨
      ∃ v ∈ l, 0 < lastOf v.y ∧ h = lastOf v.y ∧ b = ⟨v.z, v.y.pop⟩) ∧
    (∀ h b, (h, b) ∈ (split r l s).neg ↔ (h, b) ∈ s.neg ∨
      ∃ v ∈ l, lastOf v.y < 0 ∧ h = -lastOf v.y ∧ b = ⟨v.z, v.y.pop⟩) ∧
    ∀ b, b ∈ (split r l s).zero ↔ b ∈ s.zero ∨
      ∃ v ∈ l, lastOf v.y = 0 ∧ b = ⟨v.z.set r, v.y.pop⟩
  | [], s => by simp [split]
  | ⟨z, y⟩ :: l, ⟨p, q, o⟩ => by
    unfold split
    have e : y.getD (y.size - 1) 0 = lastOf y := rfl
    simp only [e]
    rcases lt_trichotomy (lastOf y) 0 with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left h]
      obtain ⟨h1, h2, h3⟩ := split_spec r l ⟨p, (-lastOf y, ⟨z, y.pop⟩) :: q, o⟩
      refine ⟨fun u b => ?_, fun u b => ?_, fun b => ?_⟩
      · rw [h1]; simp only [List.mem_cons, exists_eq_or_imp]
        exact or_congr_right ⟨Or.inr, fun h' => h'.resolve_left fun h' => by omega⟩
      · rw [h2]; simp only [List.mem_cons, exists_eq_or_imp, Prod.mk.injEq]
        constructor
        · rintro ((h' | h') | h')
          · exact Or.inr (Or.inl ⟨h, h'⟩)
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
        · rintro (h' | ⟨_, h'⟩ | h')
          · exact Or.inl (Or.inr h')
          · exact Or.inl (Or.inl h')
          · exact Or.inr h'
      · rw [h3]; simp only [List.mem_cons, exists_eq_or_imp]
        exact or_congr_right ⟨Or.inr, fun h' => h'.resolve_left fun h' => by omega⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      obtain ⟨h1, h2, h3⟩ := split_spec r l ⟨p, q, ⟨z.set r, y.pop⟩ :: o⟩
      refine ⟨fun u b => ?_, fun u b => ?_, fun b => ?_⟩
      · rw [h1]; simp only [List.mem_cons, exists_eq_or_imp]
        exact or_congr_right ⟨Or.inr, fun h' => h'.resolve_left fun h' => by omega⟩
      · rw [h2]; simp only [List.mem_cons, exists_eq_or_imp]
        exact or_congr_right ⟨Or.inr, fun h' => h'.resolve_left fun h' => by omega⟩
      · rw [h3]; simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ((h' | h') | h')
          · exact Or.inr (Or.inl ⟨h, h'⟩)
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
        · rintro (h' | ⟨_, h'⟩ | h')
          · exact Or.inl (Or.inr h')
          · exact Or.inl (Or.inl h')
          · exact Or.inr h'
    · rw [ite_eq_left h]
      obtain ⟨h1, h2, h3⟩ := split_spec r l ⟨(lastOf y, ⟨z, y.pop⟩) :: p, q, o⟩
      refine ⟨fun u b => ?_, fun u b => ?_, fun b => ?_⟩
      · rw [h1]; simp only [List.mem_cons, exists_eq_or_imp, Prod.mk.injEq]
        constructor
        · rintro ((h' | h') | h')
          · exact Or.inr (Or.inl ⟨h, h'⟩)
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
        · rintro (h' | ⟨_, h'⟩ | h')
          · exact Or.inl (Or.inr h')
          · exact Or.inl (Or.inl h')
          · exact Or.inr h'
      · rw [h2]; simp only [List.mem_cons, exists_eq_or_imp]
        exact or_congr_right ⟨Or.inr, fun h' => h'.resolve_left fun h' => by omega⟩
      · rw [h3]; simp only [List.mem_cons, exists_eq_or_imp]
        exact or_congr_right ⟨Or.inr, fun h' => h'.resolve_left fun h' => by omega⟩

/-- A pair that is not combined. -/
def Dropped (d : ℕ) (zs : List Mask) (a b : Mask) : Prop :=
  (a.inter b).count + 2 < d ∨ ∃ z ∈ zs, third (a.inter b) a b z = true

def mixed (r : ℕ) (h k : ℤ) (a b : R) : R := ⟨(a.z.inter b.z).set r, join h k a.y b.y⟩

theorem meetOne_spec (d r : ℕ) (zs : List Mask) (h : ℤ) (a : R) : ∀ (l : List (ℤ × R)) (acc : List R),
    (∀ w ∈ acc, w ∈ meetOne d r zs h a l acc) ∧
    (∀ k b, (k, b) ∈ l → Dropped d zs a.z b.z ∨ mixed r h k a b ∈ meetOne d r zs h a l acc) ∧
    ∀ w ∈ meetOne d r zs h a l acc, w ∈ acc ∨ ∃ k b, (k, b) ∈ l ∧ w = mixed r h k a b
  | [], acc => by simp [meetOne]
  | (k, b) :: l, acc => by
    have skip : Dropped d zs a.z b.z → ∀ res, res = meetOne d r zs h a l acc →
        (∀ w ∈ acc, w ∈ res) ∧
        (∀ k' b', (k', b') ∈ (k, b) :: l → Dropped d zs a.z b'.z ∨ mixed r h k' a b' ∈ res) ∧
        ∀ w ∈ res, w ∈ acc ∨ ∃ k' b', (k', b') ∈ (k, b) :: l ∧ w = mixed r h k' a b' := by
      rintro hd _ rfl
      obtain ⟨h1, h2, h3⟩ := meetOne_spec d r zs h a l acc
      refine ⟨h1, fun k' b' hm => ?_, fun w hw => ?_⟩
      · rcases List.mem_cons.1 hm with e | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact Or.inl hd
        · exact h2 k' b' hm
      · exact (h3 w hw).imp_right fun ⟨k', b', hm, e⟩ => ⟨k', b', List.mem_cons_of_mem _ hm, e⟩
    unfold meetOne
    by_cases c1 : (a.z.inter b.z).count + 2 < d
    · rw [ite_eq_left c1]; exact skip (Or.inl c1) _ rfl
    · rw [ite_eq_right c1]
      by_cases c2 : zs.any (third (a.z.inter b.z) a.z b.z) = true
      · rw [ite_eq_left c2]; exact skip (Or.inr (List.any_eq_true.1 c2)) _ rfl
      · rw [ite_eq_right c2]
        obtain ⟨h1, h2, h3⟩ := meetOne_spec d r zs h a l (mixed r h k a b :: acc)
        refine ⟨fun w hw => h1 w (List.mem_cons_of_mem _ hw), fun k' b' hm => ?_, fun w hw => ?_⟩
        · rcases List.mem_cons.1 hm with e | hm
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            exact Or.inr (h1 _ List.mem_cons_self)
          · exact h2 k' b' hm
        · rcases h3 w hw with hw | ⟨k', b', hm, e⟩
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact Or.inr ⟨k, b, List.mem_cons_self, rfl⟩
            · exact Or.inl hw
          · exact Or.inr ⟨k', b', List.mem_cons_of_mem _ hm, e⟩

theorem mem_nearest {c : ℕ} {a z : Mask} : ∀ {zs x y w : List Mask}, z ∈ nearest c a zs x y w →
    z ∈ zs ∨ z ∈ x ∨ z ∈ y ∨ z ∈ w
  | [], x, y, w, h => by simpa [nearest] using h
  | v :: l, x, y, w, h => by
    unfold nearest at h
    simp only at h
    split_ifs at h
    all_goals
      have := mem_nearest h
      simp only [List.mem_cons] at this ⊢
      tauto

theorem meetRays_spec (d r : ℕ) (w0 : Bool) (zs : List Mask) (neg : List (ℤ × R)) :
    ∀ (l : List (ℤ × R)) (acc : List R),
    (∀ w ∈ acc, w ∈ meetRays d r w0 zs neg l acc) ∧
    (∀ h a, (h, a) ∈ l → a ∈ meetRays d r w0 zs neg l acc ∧ ∀ k b, (k, b) ∈ neg →
      Dropped d zs a.z b.z ∨ mixed r h k a b ∈ meetRays d r w0 zs neg l acc) ∧
    ∀ w ∈ meetRays d r w0 zs neg l acc, w ∈ acc ∨ (∃ h, (h, w) ∈ l) ∨
      ∃ h a k b, (h, a) ∈ l ∧ (k, b) ∈ neg ∧ w = mixed r h k a b
  | [], acc => by simp [meetRays]
  | (h, a) :: l, acc => by
    unfold meetRays
    set near := if w0 then nearest (d - 2) a.z zs [] [] [] else zs with hnear
    have hsub : ∀ z ∈ near, z ∈ zs := by
      intro z hz
      rw [hnear] at hz
      split_ifs at hz
      · simpa using mem_nearest hz
      · exact hz
    obtain ⟨a1, a2, a3⟩ := meetOne_spec d r near h a neg (a :: acc)
    obtain ⟨h1, h2, h3⟩ := meetRays_spec d r w0 zs neg l (meetOne d r near h a neg (a :: acc))
    refine ⟨fun w hw => h1 w (a1 w (List.mem_cons_of_mem _ hw)), fun h' a' hm => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.1 hm with e | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨h1 _ (a1 _ List.mem_cons_self), fun k b hb => ?_⟩
        rcases a2 k b hb with hd | hd
        · exact Or.inl (hd.imp_right fun ⟨z, hz, h⟩ => ⟨z, hsub z hz, h⟩)
        · exact Or.inr (h1 _ hd)
      · exact h2 h' a' hm
    · rcases h3 w hw with hw | ⟨h', hm⟩ | ⟨h', a', k, b, hm, hb, e⟩
      · rcases a3 w hw with hw | ⟨k, b, hb, e⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact Or.inr (Or.inl ⟨h, List.mem_cons_self⟩)
          · exact Or.inl hw
        · exact Or.inr (Or.inr ⟨h, a, k, b, List.mem_cons_self, hb, e⟩)
      · exact Or.inr (Or.inl ⟨h', List.mem_cons_of_mem _ hm⟩)
      · exact Or.inr (Or.inr ⟨h', a', k, b, List.mem_cons_of_mem _ hm, hb, e⟩)

end NineSites.Topo
