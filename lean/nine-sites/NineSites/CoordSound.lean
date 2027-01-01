import NineSites.Coord
import NineSites.EnumSound
import NineSites.Metric

set_option autoImplicit false

/-! # Soundness of the enumeration in coordinates -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-- The matrix stored in an array. -/
def matOf (n : ℕ) (x : Array Int) (i j : Fin n) : ℝ :=
  if i = j then (x.getD 0 0 : ℝ) else if i < j then (x.getD (entry i j) 0 : ℝ) else x.getD (entry j i) 0

theorem matOf_mat (n : ℕ) (x : Array Int) : Mat (x.getD 0 0 : ℝ) (matOf n x) := by
  refine ⟨fun i j => ?_, fun i => by simp [matOf]⟩
  unfold matOf
  by_cases h : i = j
  · subst h; rfl
  · rcases lt_or_gt_of_ne h with h' | h'
    · simp only [h, Ne.symm h, h', not_lt.2 h'.le, if_true, if_false]
    · simp only [h, Ne.symm h, h', not_lt.2 h'.le, if_true, if_false]

/-- The vector of row values. -/
def vecOf (n : ℕ) (x : Array Int) : RowT n → ℝ := slack (x.getD 0 0 : ℝ) (matOf n x)

theorem vecOf_mem (n : ℕ) (x : Array Int) : vecOf n x ∈ En n := slack_mem (matOf_mat n x)

theorem ev_enc {n : ℕ} (x : Array Int) (q : RowT n) : ((ev x (enc q) : ℤ) : ℝ) = vecOf n x q := by
  obtain ⟨⟨i, j, k, b, c⟩, h1, h2⟩ := q
  have h3 : i < k := lt_trans h1 h2
  simp only at h1 h2 h3
  unfold vecOf slack rho matOf ev enc
  simp only [h1, h2, h3, h1.ne, h2.ne, h3.ne, if_true, if_false]
  cases b <;> cases c <;> simp [sg]

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)}

/-- `ws` lists the rows in the program's list. -/
def Lists (val : Array Int → J → ℝ) (ws : ℕ → J) (l : List Row) (r : ℕ) : Prop :=
  ∀ p q, l[p]? = some q → ∀ x, ((ev x q : ℤ) : ℝ) = val x (ws (r + p))

omit [Fintype J] [DecidableEq J] in
theorem Lists.tail {val : Array Int → J → ℝ} {ws : ℕ → J} {q : Row} {l : List Row} {r : ℕ}
    (h : Lists val ws (q :: l) r) : Lists val ws l (r + 1) := fun p q' hq x => by
  rw [show r + 1 + p = r + (p + 1) by omega]; exact h (p + 1) q' (by simpa using hq) x

omit [Fintype J] [DecidableEq J] in
theorem Lists.head {val : Array Int → J → ℝ} {ws : ℕ → J} {q : Row} {l : List Row} {r : ℕ}
    (h : Lists val ws (q :: l) r) (x : Array Int) : ((ev x q : ℤ) : ℝ) = val x (ws r) :=
  h 0 q rfl x

omit [Fintype J] [DecidableEq J] in
theorem has_zeros {val : Array Int → J → ℝ} {ws : ℕ → J} (x : Array Int) : ∀ (l : List Row) (r : ℕ)
    (m : Mask), Lists val ws l r → r + l.length ≤ 192 → ∀ p < 192, (zeros x l r m).has p = true ↔
      m.has p = true ∨ (r ≤ p ∧ p < r + l.length ∧ val x (ws p) = 0)
  | [], r, m, _, _, p, _ => by
    simp only [zeros, List.length_nil, add_zero]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
  | q :: l, r, m, hl, hr, p, hp => by
    rw [List.length_cons] at hr
    have h0 := hl.head x
    have key : ev x q = 0 ↔ val x (ws r) = 0 := by rw [← h0]; norm_cast
    unfold zeros
    rw [has_zeros x l (r + 1) _ hl.tail (by omega) p hp, List.length_cons]
    by_cases h : ev x q = 0
    · rw [ite_eq_left h, has_set _ _ _ (by omega) hp, Bool.or_eq_true, decide_eq_true_iff]
      constructor
      · rintro ((h1 | rfl) | ⟨h1, h2, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨le_rfl, by omega, key.1 h⟩
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · rintro (h1 | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inl h1)
        · rcases h1.eq_or_lt with rfl | h1
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨by omega, by omega, h3⟩
    · rw [ite_eq_right h]
      constructor
      · rintro (h1 | ⟨h1, h2, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · rintro (h1 | ⟨h1, h2, h3⟩)
        · exact Or.inl h1
        · rcases h1.eq_or_lt with rfl | h1
          · exact absurd (key.2 h3) h
          · exact Or.inr ⟨by omega, by omega, h3⟩

theorem has_empty (p : ℕ) : (⟨0, 0, 0⟩ : Mask).has p = false := by
  rw [has_eq]; unfold Mask.word; split_ifs <;> simp

omit [Fintype J] [DecidableEq J] in
theorem dual_spec {val : Array Int → J → ℝ} {ws : ℕ → J} (x : Array Int) (i : ℕ) :
    ∀ (l : List Row) (r : ℕ), Lists val ws l r → dual x i l r = true → ∀ p, r ≤ p →
      p < r + l.length → (p = i → 0 < val x (ws p)) ∧ (p ≠ i → val x (ws p) = 0)
  | [], r, _, _, p, h1, h2 => by simp at h2; omega
  | q :: l, r, hl, h, p, h1, h2 => by
    unfold dual at h
    rw [Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h1
    · have h0 := hl.head x
      rw [← h0]
      by_cases hi : r = i
      · rw [ite_eq_left hi, decide_eq_true_iff] at h
        exact ⟨fun _ => by exact_mod_cast h.1, fun h' => absurd hi h'⟩
      · rw [ite_eq_right hi, decide_eq_true_iff] at h
        exact ⟨fun h' => absurd h' hi, fun _ => by exact_mod_cast h.1⟩
    · exact dual_spec x i l (r + 1) hl.tail h.2 p h1 (by rw [List.length_cons] at h2; omega)

/-- What a successful start gives. -/
theorem base_spec {val : Array Int → J → ℝ} {ws : ℕ → J} {front rest : List Row} :
    ∀ (xs : List (Array Int)) (i : ℕ) (l : List Ray), base front rest xs i = some l →
      (∀ p x, xs[p]? = some x → dual x (i + p) front 0 = true) ∧
      ∀ v, v ∈ l ↔ ∃ x ∈ xs, v = ⟨zeros x front 0 ⟨0, 0, 0⟩, rest.map (ev x)⟩
  | [], i, l, h => by
    simp only [base, Option.some.injEq] at h
    subst h; simp
  | x :: xs, i, l, h => by
    unfold base at h
    by_cases hd : dual x i front 0 = true
    · rw [ite_eq_left hd] at h
      cases hb : base front rest xs (i + 1) with
      | none => rw [hb] at h; simp at h
      | some t =>
        rw [hb] at h
        simp only [Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := base_spec (val := val) (ws := ws) xs (i + 1) t hb
        refine ⟨fun p y hy => ?_, fun v => ?_⟩
        · rcases p with _ | p
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
            subst hy; exact hd
          · rw [show i + (p + 1) = i + 1 + p by omega]
            exact h1 p y (by simpa using hy)
        · rw [← h, List.mem_cons, h2]
          simp only [List.mem_cons, exists_eq_or_imp]
    · rw [ite_eq_right hd] at h; simp at h

/-- A dual family on `d` rows determines the dimension and the values on the other rows. -/
theorem determined {W B : Finset J} (hB : B ⊆ W) (v : J → J → ℝ) (hv : ∀ i ∈ B, v i ∈ E)
    (h1 : ∀ i ∈ B, 0 < v i i) (h0 : ∀ i ∈ B, ∀ j ∈ B, j ≠ i → v i j = 0)
    (hd : dim E W ≤ B.card) :
    dim E W = B.card ∧ ∀ y ∈ E, (∀ j ∈ B, y j = 0) → ∀ j ∈ W, y j = 0 := by
  classical
  let f : (W → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, hB j.2⟩
  let g := f.domRestrict (E.map (res W))
  have hsurj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨⟨res W (∑ i : B, (y i / v i i) • v i), Submodule.mem_map_of_mem
      (E.sum_mem fun i _ => E.smul_mem _ (hv i i.2))⟩, funext fun j => ?_⟩
    show (∑ i : B, (y i / v i i) • v i) j.val = y j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact div_mul_cancel₀ _ (h1 j j.2).ne'
    · intro i _ hij
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h0 i i.2 j j.2 fun e => hij (Subtype.ext e.symm), mul_zero]
    · exact fun h => absurd (mem_univ j) h
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  rw [hsurj, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  have h3 : finrank ℝ (E.map (res W)) = dim E W := rfl
  rw [h3] at h2
  refine ⟨by omega, fun y hy hz j hj => ?_⟩
  have h4 : finrank ℝ (LinearMap.ker g) = 0 := by omega
  have h5 := Submodule.finrank_eq_zero.1 h4
  have h6 : (⟨res W y, Submodule.mem_map_of_mem hy⟩ : E.map (res W)) ∈ LinearMap.ker g :=
    LinearMap.mem_ker.2 (funext fun i => hz i i.2)
  rw [h5, Submodule.mem_bot] at h6
  exact congrFun (congrArg Subtype.val h6) ⟨j, hj⟩

/-- **The enumeration is complete.** `ws` lists the rows of a cone of dimension at most the
number of rows in `front`. Every ray has its zero set in the list. -/
theorem rays_sound {val : Array Int → J → ℝ} (hval : ∀ x, val x ∈ E) {ws : ℕ → J}
    {front rest : List Row} {xs : List (Array Int)} {l : List Ray}
    (h : rays front rest xs = some l) (hws : Lists val ws (front ++ rest) 0)
    (hd : dim E (firstRows ws (front.length + rest.length)) ≤ front.length) :
    (∀ v ∈ l, ∃ a, Desc E ws (front.length + rest.length) 0 v a) ∧
    ∀ y, Cone.Ray E (firstRows ws (front.length + rest.length)) y →
      ∃ v ∈ l, ∀ p < 192, v.z.has p = true ↔ p < front.length + rest.length ∧ y (ws p) = 0 := by
  classical
  unfold rays at h
  by_cases hc : xs.length = front.length ∧ front.length + rest.length ≤ 192
  swap
  · rw [ite_eq_right hc] at h; simp at h
  rw [ite_eq_left hc] at h
  obtain ⟨hlen, h192⟩ := hc
  cases hb : base front rest xs 0 with
  | none => rw [hb] at h; simp at h
  | some l0 =>
  rw [hb] at h
  simp only [Option.some.injEq] at h
  obtain ⟨hdual, hmem⟩ := base_spec (val := val) (ws := ws) xs 0 l0 hb
  set d := front.length with hdd
  set n := rest.length with hnn
  have hwf : Lists val ws front 0 := fun p q hq x => hws p q (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1]; exact hq) x
  have hwr : Lists val ws rest d := fun p q hq x => by
    have := hws (d + p) q (by
      rw [List.getElem?_append_right (by omega), hdd, Nat.add_sub_cancel_left]; exact hq) x
    rwa [zero_add] at this
  -- the dual family
  have hx : ∀ i < d, ∃ x ∈ xs, 0 < val x (ws i) ∧ ∀ p < d, p ≠ i → val x (ws p) = 0 := by
    intro i hi
    have h1 : xs[i]? = some (xs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h2 := dual_spec _ _ front 0 hwf (hdual i _ h1)
    simp only [zero_add] at h2
    exact ⟨_, List.getElem_mem (by omega), (h2 i (Nat.zero_le _) (by omega)).1 rfl,
      fun p hp hne => (h2 p (Nat.zero_le _) (by omega)).2 hne⟩
  have hx' : ∀ x ∈ xs, ∃ i < d, 0 < val x (ws i) ∧ ∀ p < d, p ≠ i → val x (ws p) = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h2 := dual_spec _ _ front 0 hwf (hdual i _ (List.getElem?_eq_getElem hi))
    simp only [zero_add] at h2
    exact ⟨i, by omega, (h2 i (Nat.zero_le _) (by omega)).1 rfl,
      fun p hp hne => (h2 p (Nat.zero_le _) (by omega)).2 hne⟩
  choose! f hf hf1 hf0 using hx
  have hinj : ∀ i < d, ∀ j < d, ws i = ws j → i = j := by
    intro i hi j hj e
    by_contra hne
    have h1 := hf1 i hi
    rw [e, hf0 i hi j hj (Ne.symm hne)] at h1
    exact lt_irrefl _ h1
  -- the family indexed by the rows
  let ix : J → ℕ := fun j => if h : ∃ p < d, ws p = j then h.choose else 0
  have hix : ∀ p < d, ix (ws p) = p := fun p hp => by
    have h : ∃ q < d, ws q = ws p := ⟨p, hp, rfl⟩
    simp only [ix, dite_eq_left h]
    exact hinj _ h.choose_spec.1 _ hp h.choose_spec.2
  let v : J → J → ℝ := fun j => val (f (ix j))
  have hv : ∀ i ∈ firstRows ws d, v i ∈ E := fun i _ => hval _
  have hv1 : ∀ i ∈ firstRows ws d, 0 < v i i := firstRows_forall.2 fun p hp => by
    simp only [v, hix p hp]; exact hf1 p hp
  have hv0 : ∀ i ∈ firstRows ws d, ∀ j ∈ firstRows ws d, j ≠ i → v i j = 0 :=
    firstRows_forall.2 fun p hp => firstRows_forall.2 fun q hq hne => by
      simp only [v, hix p hp]
      exact hf0 p hp q hq fun e => hne (by rw [e])
  have hcard : (firstRows ws d).card = d := by
    rw [firstRows, card_image_of_injOn, card_range]
    intro i hi j hj e
    exact hinj i (mem_range.1 hi) j (mem_range.1 hj) e
  have hmono : ∀ {p q : ℕ}, p ≤ q → firstRows ws p ⊆ firstRows ws q := fun h =>
    image_subset_image (range_subset_range.2 h)
  have hdim : ∀ q, d ≤ q → q ≤ d + n → dim E (firstRows ws q) = d := by
    intro q h1 h2
    have h3 : dim E (firstRows ws q) ≤ dim E (firstRows ws (d + n)) := by
      let g : (firstRows ws (d + n) → ℝ) →ₗ[ℝ] (firstRows ws q → ℝ) :=
        LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, hmono h2 j.2⟩
      have : (E.map (res (firstRows ws (d + n)))).map g = E.map (res (firstRows ws q)) := by
        rw [← Submodule.map_comp]; rfl
      rw [dim, ← this]
      exact Submodule.finrank_map_le _ _
    have := (determined (hmono h1) v hv hv1 hv0 (by rw [hcard]; omega)).1
    rwa [hcard] at this
  have hdet := (determined (hmono (Nat.le_add_right d n)) v hv hv1 hv0 (by rw [hcard]; omega)).2
  -- the start
  have hG : Good E ws d n l0 := by
    have hdesc : ∀ x ∈ xs, Desc E ws d n ⟨zeros x front 0 ⟨0, 0, 0⟩, rest.map (ev x)⟩ (val x) := by
      intro x hx
      obtain ⟨i, hi, h1, h2⟩ := hx' x hx
      refine ⟨hval x, fun p hp => ?_, ⟨i, hi, h1.ne'⟩, fun p hp => ?_, ?_⟩
      · by_cases hpi : p = i
        · rw [hpi]; exact h1.le
        · exact (h2 p hp hpi).ge
      · rw [has_zeros x front 0 _ hwf (by omega) p hp, has_empty]
        simp [hdd]
      · rw [List.map_map]
        refine List.ext_getElem (by simp [hnn]) fun p h3 h4 => ?_
        simp only [List.getElem_map, Function.comp, List.getElem_range', one_mul]
        have h5 : p < rest.length := by simpa using h3
        exact hwr p _ (List.getElem?_eq_getElem h5) x
    refine ⟨fun v hv => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (hmem v).1 hv
      exact ⟨_, hdesc x hx⟩
    · have hcov := covers_base v hv hv1 hv0
      refine ⟨?_, ?_, fun y hy => ?_⟩
      · rintro a ⟨_, _, h⟩; exact h.mem
      · rintro a ⟨_, _, h⟩; exact firstRows_forall.2 h.nonneg
      · obtain ⟨_, ⟨i, hi, rfl⟩, c, hc, h⟩ := hcov.ray y hy
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
        have hp := mem_range.1 hp
        refine ⟨_, ⟨_, (hmem _).2 ⟨f (ix (ws p)), ?_, rfl⟩, hdesc _ ?_⟩, c, hc, h⟩ <;>
          (rw [hix p hp]; exact hf p hp)
  have hfin := good_insertAll (d := d) n d l0 hG h192 (fun q h1 h2 => hdim q h1 h2)
    fun q h1 h2 y hy h3 => hdet y hy h3 _ (mem_firstRows h2)
  rw [h] at hfin
  refine ⟨hfin.real, fun y hy => ?_⟩
  obtain ⟨a, ⟨v, hv, hD⟩, c, hc, h3⟩ := hfin.covers.ray y hy
  refine ⟨v, hv, fun p hp => ?_⟩
  rw [hD.zero p hp]
  refine and_congr_right fun h4 => ?_
  rw [h3 _ (mem_firstRows h4), mul_eq_zero, or_iff_right hc.ne']

end NineSites.Topo
