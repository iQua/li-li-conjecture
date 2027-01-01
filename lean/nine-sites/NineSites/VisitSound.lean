import NineSites.BudgetSound
import NineSites.ConeSound
import NineSites.Walk

set_option autoImplicit false

/-! # Soundness of one visit -/
namespace NineSites.Topo
open Finset Module NineSites.Cone

/-- Rows are numbered by their positions. -/
def pos (p : ℕ) : Fin 192 := Fin.ofNat 192 p

theorem pos_val {p : ℕ} (h : p < 192) : (pos p).val = p := Nat.mod_eq_of_lt h

theorem pos_eq (j : Fin 192) : pos j.val = j := Fin.ext (pos_val j.isLt)

theorem mem_mask {m : Mask} {p : ℕ} (h : p < 192) : pos p ∈ m.toSet ↔ m.has p = true := by
  rw [mem_toSet, pos_val h]

variable {E : Submodule ℝ (Fin 192 → ℝ)} {rows : Array Row}

/-- The permutation behind a table. -/
def Rep (g : Sym) (γ : Equiv.Perm (Fin 192)) : Prop := ∀ m : Mask, (g.act m).toSet = img γ m.toSet

theorem Rep.unique {g : Sym} {γ δ : Equiv.Perm (Fin 192)} (h : Rep g γ) (h' : Rep g δ) : γ = δ := by
  ext v
  have h1 : ((⟨0, 0, 0⟩ : Mask).set v.val).toSet = {v} := by
    ext u
    rw [mem_toSet, has_set _ _ _ v.isLt u.isLt, has_empty, Bool.false_or, decide_eq_true_iff,
      mem_singleton, Fin.ext_iff]
  have h2 := (h ((⟨0, 0, 0⟩ : Mask).set v.val)).symm.trans (h' _)
  rw [h1] at h2
  simp only [img, map_singleton, singleton_inj, Equiv.coe_toEmbedding] at h2
  rw [h2]

def gens (G : List Sym) : Set (Equiv.Perm (Fin 192)) := {γ | ∃ g ∈ G, Rep g γ}

/-- The tables belong to permutations that preserve `E` and the rows of `w`. -/
def Auts (E : Submodule ℝ (Fin 192 → ℝ)) (w : Mask) (G : List Sym) : Prop :=
  ∀ g ∈ G, (∃ γ, Rep g γ ∧ γ ∈ Pres E) ∧ g.act w = w

theorem Auts.gens {w : Mask} {G : List Sym} (h : Auts E w G) : Gens E w.toSet (gens G) := by
  constructor
  · rintro γ ⟨g, hg, hr⟩
    obtain ⟨⟨δ, hd, hp⟩, _⟩ := h g hg
    rwa [hr.unique hd]
  · rintro γ ⟨g, hg, hr⟩
    rw [← hr, (h g hg).2]

theorem sim_act {w : Mask} {G : List Sym} (h : Auts E w G) {g : Sym} (hg : g ∈ G) (m : Mask) :
    Sim (gens G) m.toSet (g.act m).toSet := by
  obtain ⟨⟨γ, hr, _⟩, _⟩ := h g hg
  rw [hr]; exact Sim.of_mem (show γ ∈ gens G from ⟨g, hg, hr⟩) _

/-! ### Specification of a solver -/

def IsItem (M : Model E rows pos) (w : Mask) (it : Item) : Prop :=
  it.2.size = 37 ∧ Cand E w.toSet it.1.toSet (M.val it.2)

structure Sound (M : Model E rows pos) (w : Mask) (d : ℕ) (G : List Sym) (ans : List Item) : Prop where
  dim : Cone.dim E w.toSet = d
  item : ∀ it ∈ ans, IsItem M w it
  all : ∀ y, Cone.Ray E w.toSet y → ∃ it ∈ ans, Sim (gens G) it.1.toSet (zset w.toSet y)

/-- The rows of `w` are rows of the array. -/
def InRows (rows : Array Row) (w : Mask) : Prop := ∀ p < 192, w.has p = true → p < rows.size

theorem mem_bitsTo (m : Mask) : ∀ (n : ℕ) (l : List ℕ) (p : ℕ), p ∈ bitsTo m n l ↔
    (p < n ∧ m.has p = true) ∨ p ∈ l
  | 0, l, p => by simp [bitsTo]
  | n + 1, l, p => by
    unfold bitsTo
    rw [mem_bitsTo m n]
    by_cases h : m.has n = true
    · rw [ite_eq_left h, List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | rfl | h1)
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr h1
      · rintro (⟨h1, h2⟩ | h1)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h1)
    · rw [ite_eq_right h]
      refine or_congr_left ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
      · exact h1
      · exact absurd h2 h

theorem mem_bits {n : ℕ} {m : Mask} {p : ℕ} : p ∈ bits n m ↔ p < n ∧ m.has p = true := by
  rw [bits, mem_bitsTo]; simp

theorem has_foldl : ∀ (l : List (ℕ × Array Int)) (m : Mask), (∀ q ∈ l, q.1 < 192) → ∀ p < 192,
    ((l.foldl (fun m p => m.set p.1) m).has p = true ↔ m.has p = true ∨ ∃ q ∈ l, q.1 = p)
  | [], m, _, p, _ => by simp
  | q :: l, m, hl, p, hp => by
    rw [List.foldl_cons, has_foldl l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) p hp,
      has_set _ _ _ (hl q List.mem_cons_self) hp, Bool.or_eq_true, decide_eq_true_iff]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    exact or_congr_right (or_congr_left eq_comm)

theorem solve_sound (M : Model E rows pos) (h192 : rows.size ≤ 192) {w : Mask} (hw : InRows rows w)
    {d lim : ℕ} {f f' : Frame} {ans : List Item} (hd : Cone.dim E w.toSet ≤ d) (G : List Sym)
    (h : solve rows w d lim f = (some ans, f')) : Sound M w d G ans := by
  unfold solve at h
  dsimp only at h
  generalize f.fit rows w d = f1 at h
  generalize f1.basis w = b at h
  set fm := b.foldl (fun m p => m.set p.1) (⟨0, 0, 0⟩ : Mask) with hfm
  set front := b.map fun p => (p.1, rows.getD p.1 default) with hfront
  set rest := ((bits rows.size w).filter fun p => !fm.has p).map
    fun p => (p, rows.getD p default) with hrest
  split at h
  · simp at h
  rename_i hc
  rw [Bool.or_eq_true, not_or, decide_eq_true_iff, not_not] at hc
  obtain ⟨hlen, hany⟩ := hc
  have hfr : ∀ q ∈ front, w.has q.1 = true ∧ q.1 < rows.size := by
    intro q hq
    by_contra hn
    refine hany (List.any_eq_true.2 ⟨q, hq, ?_⟩)
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff]
    rw [not_and_or, Bool.not_eq_true, not_lt] at hn
    exact hn
  rw [Prod.mk.injEq, Option.map_eq_some_iff] at h
  obtain ⟨⟨l, hl, rfl⟩, -⟩ := h
  let U : Finset ℕ := (front.map (·.1)).toFinset ∪ (rest.map (·.1)).toFinset
  have hU : ∀ p, p ∈ U ↔ (∃ q ∈ front, q.1 = p) ∨ ∃ q ∈ rest, q.1 = p := fun p => by simp [U]
  have hof : OfRows rows front := fun q hq => by
    refine ⟨(hfr q hq).2, ?_⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
    rfl
  have hor : ∀ q ∈ rest, q.1 < rows.size ∧ w.has q.1 = true := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact mem_bits.1 (List.mem_filter.1 hp).1
  have hor' : OfRows rows rest := fun q hq => by
    refine ⟨(hor q hq).1, ?_⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
    rfl
  have hb : ∀ q ∈ b, q.1 < 192 := fun q hq =>
    lt_of_lt_of_le (hfr _ (List.mem_map.2 ⟨q, hq, rfl⟩)).2 h192
  have hUw : ∀ p, p ∈ U ↔ p < rows.size ∧ w.has p = true := by
    intro p
    rw [hU]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨(hfr q hq).2, (hfr q hq).1⟩
      · exact hor q hq
    · rintro ⟨h1, h2⟩
      by_cases h3 : fm.has p = true
      · rw [hfm, has_foldl b _ hb p (by omega), has_empty] at h3
        obtain ⟨q, hq, rfl⟩ := h3.resolve_left (by decide)
        exact Or.inl ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨mem_bits.2 ⟨h1, h2⟩, by simp [h3]⟩,
          rfl⟩, rfl⟩
  have hset : rowSet pos U = w.toSet := by
    ext j
    rw [rowSet, mem_image, mem_toSet]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := (hUw p).1 hp
      rw [pos_val (by omega)]; exact h2
    · intro h1
      exact ⟨j.val, (hUw _).2 ⟨hw _ j.isLt h1, h1⟩, pos_eq j⟩
  obtain ⟨h1, h2⟩ := cone_fine M hl hof hor' h192 hU (by rw [hset, hlen]; exact hd)
  rw [hset, hlen] at h1
  have hz : ∀ (z : Mask) (y : Fin 192 → ℝ), (∀ p < 192, z.has p = true ↔ p ∈ U ∧ y (pos p) = 0) →
      zset w.toSet y = z.toSet := by
    intro z y hzy
    ext j
    rw [mem_zset, mem_toSet, mem_toSet, hzy _ j.isLt, hUw, pos_eq]
    exact and_congr_left fun _ => ⟨fun h => ⟨hw _ j.isLt h, h⟩, And.right⟩
  refine ⟨h1, fun it hit => ?_, fun y hy => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hit
    have h3 := h2.real v hv
    refine ⟨by simpa using h3.size, M.mem _, ?_, ?_, hz _ _ h3.zero⟩
    · rw [← hset]; exact rowSet_forall.2 h3.nonneg
    · obtain ⟨p, hp, hne⟩ := h3.ne
      exact ⟨pos p, by rw [← hset]; exact mem_image_of_mem _ hp, hne⟩
  · obtain ⟨v, hv, _, h3⟩ := h2.ray (y := y) (by rw [hset]; exact hy)
    refine ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
    rw [hz _ _ h3]; exact Sim.refl _

/-! ### Neighbors -/

section
variable {T X : ℕ → ℝ}

/-- `a / c` is the least ratio on the rows in `Q`, attained on the rows of the mask. -/
structure Least (T X : ℕ → ℝ) (Q : ℕ → Prop) (a c : ℤ) (m : Mask) : Prop where
  pos : 0 < c
  nonneg : ∀ p, Q p → 0 ≤ c * T p - a * X p
  zero : ∀ p < 192, m.has p = true ↔ Q p ∧ c * T p - a * X p = 0
  some : ∃ p, Q p ∧ c * T p - a * X p = 0

theorem ratio_spec (t : Array Int) : ∀ (l : List (Int × ℕ × Row)) (Q : ℕ → Prop) (a c : ℤ) (m : Mask),
    Least T X Q a c m → (∀ p, Q p → 0 < X p) →
    (∀ e ∈ l, (e.1 : ℝ) = X e.2.1 ∧ 0 < e.1 ∧ ((ev t e.2.2 : ℤ) : ℝ) = T e.2.1 ∧ e.2.1 < 192) →
    Least T X (fun p => Q p ∨ ∃ e ∈ l, e.2.1 = p) (ratio t l a c m).1 (ratio t l a c m).2.1
      (ratio t l a c m).2.2
  | [], Q, a, c, m, h, _, _ => by simpa [ratio] using h
  | (v, p, r) :: l, Q, a, c, m, h, hX, hl => by
    obtain ⟨h1, h2, h3, h4⟩ := hl _ List.mem_cons_self
    simp only at h1 h2 h3 h4
    have h2' : (0 : ℝ) < X p := by rw [← h1]; exact_mod_cast h2
    have hc : (0 : ℝ) < c := by exact_mod_cast h.pos
    have hv : ((ev t r * c - a * v : ℤ) : ℝ) = c * T p - a * X p := by
      push_cast; rw [h1, h3]; ring
    have hX' : ∀ q, Q q ∨ q = p → 0 < X q := by
      rintro q (hq | rfl)
      · exact hX q hq
      · exact h2'
    have hiff : ∀ q, ((Q q ∨ q = p) ∨ ∃ e ∈ l, e.2.1 = q) ↔ Q q ∨ ∃ e ∈ (v, p, r) :: l, e.2.1 = q := by
      intro q
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      exact or_congr_right (or_congr_left eq_comm)
    have hrec : ∀ a' c' m', Least T X (fun q => Q q ∨ q = p) a' c' m' →
        Least T X (fun q => Q q ∨ ∃ e ∈ (v, p, r) :: l, e.2.1 = q) (ratio t l a' c' m').1
          (ratio t l a' c' m').2.1 (ratio t l a' c' m').2.2 := by
      intro a' c' m' h'
      have := ratio_spec t l _ a' c' m' h' hX' fun e he => hl e (List.mem_cons_of_mem _ he)
      simpa only [hiff] using this
    unfold ratio
    simp only
    by_cases hd : ev t r * c - a * v < 0
    · rw [ite_eq_left hd]
      have hd' : (c : ℝ) * T p - a * X p < 0 := by rw [← hv]; exact_mod_cast hd
      have hold : ∀ q, Q q → 0 < (v : ℝ) * T q - (ev t r : ℤ) * X q := by
        intro q hq
        rw [h1, h3]
        have a1 := h.nonneg q hq
        have a2 := hX q hq
        have a3 : 0 < (c : ℝ) * (X p * T q - T p * X q) := by nlinarith
        exact (mul_pos_iff_of_pos_left hc).1 a3
      have hself : (v : ℝ) * T p - (ev t r : ℤ) * X p = 0 := by rw [h1, h3]; ring
      refine hrec _ _ _ ⟨h2, ?_, fun q hq => ?_, ⟨p, Or.inr rfl, hself⟩⟩
      · rintro q (hq | rfl)
        · exact (hold q hq).le
        · exact hself.ge
      · rw [has_set _ _ _ h4 hq, has_empty, Bool.false_or, decide_eq_true_iff]
        constructor
        · rintro rfl; exact ⟨Or.inr rfl, hself⟩
        · rintro ⟨hq' | rfl, h0⟩
          · exact absurd h0 (hold q hq').ne'
          · rfl
    · rw [ite_eq_right hd]
      have hd' : 0 ≤ (c : ℝ) * T p - a * X p := by rw [← hv]; exact_mod_cast not_lt.1 hd
      have h0 : ev t r * c - a * v = 0 ↔ (c : ℝ) * T p - a * X p = 0 := by rw [← hv]; norm_cast
      refine hrec _ _ _ ⟨h.pos, ?_, fun q hq => ?_, ?_⟩
      · rintro q (hq | rfl)
        · exact h.nonneg q hq
        · exact hd'
      · by_cases hz : ev t r * c - a * v = 0
        · rw [ite_eq_left hz, has_set _ _ _ h4 hq, Bool.or_eq_true, h.zero q hq, decide_eq_true_iff]
          constructor
          · rintro (⟨a1, a2⟩ | rfl)
            · exact ⟨Or.inl a1, a2⟩
            · exact ⟨Or.inr rfl, h0.1 hz⟩
          · rintro ⟨a1 | rfl, a2⟩
            · exact Or.inl ⟨a1, a2⟩
            · exact Or.inr rfl
        · rw [ite_eq_right hz, h.zero q hq]
          constructor
          · exact fun ⟨a1, a2⟩ => ⟨Or.inl a1, a2⟩
          · rintro ⟨a1 | rfl, a2⟩
            · exact ⟨a1, a2⟩
            · exact absurd (h0.2 a2) hz
      · obtain ⟨q, hq, h5⟩ := h.some
        exact ⟨q, Or.inl hq, h5⟩

end

/-- The item gives a neighbor that is known up to the group. -/
def Near (W : Finset (Fin 192)) (S : Set (Equiv.Perm (Fin 192))) (P : Set (Finset (Fin 192)))
    (x t : Fin 192 → ℝ) : Prop :=
  ∃ a c : ℝ, 0 < c ∧ (∀ j ∈ W, 0 ≤ c * t j - a * x j) ∧ (∃ k ∈ W, x k ≠ 0 ∧ c * t k - a * x k = 0) ∧
    ∃ A ∈ P, Sim S A (zset W fun j => c * t j - a * x j)

theorem Near.mono {W : Finset (Fin 192)} {S : Set (Equiv.Perm (Fin 192))}
    {P Q : Set (Finset (Fin 192))} {x t : Fin 192 → ℝ} (h : Near W S P x t) (hPQ : P ⊆ Q) :
    Near W S Q x t := by
  obtain ⟨a, c, h1, h2, h3, A, hA, h4⟩ := h
  exact ⟨a, c, h1, h2, h3, A, hPQ hA, h4⟩

theorem seen_of_near {M : Model E rows pos} {W : Finset (Fin 192)} {S : Set (Equiv.Perm (Fin 192))}
    (hS : Gens E W S) {P : Set (Finset (Fin 192))} {x : Fin 192 → ℝ} (hx : Cone.Ray E W x) {z : Mask}
    (hz : zset W x = z.toSet) {d : ℕ} {G : List Sym} (hG : Auts E z G) (hGS : gens G ⊆ S)
    {l : List Item} (hl : Sound M z d G l) (hn : ∀ it ∈ l, Near W S P x (M.val it.2)) :
    Seen E W S P z.toSet := by
  intro t ht
  obtain ⟨it, hit, γ, hγ, e⟩ := hl.all t ht
  obtain ⟨p1, f1⟩ := hG.gens.closure hγ
  obtain ⟨p2, f2⟩ := hS.closure (Subgroup.closure_mono hGS hγ)
  obtain ⟨a, c, hc, hnn, ⟨k, hk, hxk, h0⟩, A, hA, hs⟩ := hn it hit
  have hT := (hl.item it hit).2
  -- the direction of the item is a ray
  have h1 : Cone.Ray E z.toSet (tw γ⁻¹ t) := by
    have h2 := ht.tw (Pres.inv p1)
    rwa [show img γ⁻¹ z.toSet = z.toSet from by conv_lhs => rw [← f1, img_inv]] at h2
  have h3 : zset z.toSet (tw γ⁻¹ t) = it.1.toSet := by
    have h2 := zset_tw γ⁻¹ z.toSet t
    rw [show img γ⁻¹ z.toSet = z.toSet from by conv_lhs => rw [← f1, img_inv], e, img_inv] at h2
    exact h2
  have h4 : Cone.Ray E z.toSet (M.val it.2) := h1.of_zero (by rw [h3]; exact hT)
  have h5 := hx.pivot_at (t := M.val it.2) (by rw [hz]; exact h4) hc hnn hk hxk h0
  have h6 : zset W x ∩ zset W (fun j => c * M.val it.2 j - a * x j) = _ := pivot_trace hc
  rw [hz, hT.zero] at h6
  set y := fun j => c * M.val it.2 j - a * x j with hy
  have h7 : zset W (tw γ y) = img γ (zset W y) := by rw [← zset_tw, f2]
  refine ⟨tw γ y, by have := h5.tw p2; rwa [f2] at this, ?_, ?_, A, hA, ?_⟩
  · rw [h7]
    intro h8
    rw [← f1] at h8
    have h9 : k ∈ zset W y := mem_zset.2 ⟨hk, h0⟩
    rw [img_inj h8, ← hz, mem_zset] at h9
    exact hxk h9.2
  · rw [h7, e, ← h6, img_inter, f1]
  · rw [h7]; exact hs.trans ⟨γ, Subgroup.closure_mono hGS hγ, rfl⟩

end NineSites.Topo
