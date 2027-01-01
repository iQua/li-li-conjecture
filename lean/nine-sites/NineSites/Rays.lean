import NineSites.Parity

set_option autoImplicit false

/-!
# Extreme rays and the selection rule

An extreme ray of the cone `{y | ∀ j, 0 ≤ y (R j)}` is determined by its zero set. For generic
levels `b`, the sets selected at a ray `v` are the vertices of `{y | b j ≤ y (R j), v (R j) = 0}`
modulo `v`. They are counted along the sets with one row fewer.
-/
namespace NineSites.Sep
open Finset Module

variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] (R : J → V)

open Classical in
/-- The rows vanishing at `v`. -/
noncomputable def zs (v : Dual ℝ V) : Finset J := univ.filter fun j => v (R j) = 0

structure IsRay (v : Dual ℝ V) : Prop where
  ne : v ≠ 0
  nonneg : ∀ j, 0 ≤ v (R j)
  ray : ∀ y : Dual ℝ V, (∀ j, v (R j) = 0 → y (R j) = 0) → ∃ a : ℝ, y = a • v

omit [DecidableEq J] [FiniteDimensional ℝ V] in
theorem mem_zs {v : Dual ℝ V} {j : J} : j ∈ zs R v ↔ v (R j) = 0 := by simp [zs]

variable {R}

omit [DecidableEq J] [FiniteDimensional ℝ V] in
theorem zs_smul {v h : Dual ℝ V} (hh : h ≠ 0) {a : ℝ} (e : h = a • v) : zs R h = zs R v := by
  have ha : a ≠ 0 := by rintro rfl; exact hh (by simpa using e)
  ext j
  rw [mem_zs, mem_zs, e, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right ha]

omit [DecidableEq J] [FiniteDimensional ℝ V] in
theorem IsRay.eq_of_subset {v h : Dual ℝ V} (hv : IsRay R v) (hh : IsRay R h)
    (hs : zs R v ⊆ zs R h) : zs R h = zs R v := by
  obtain ⟨a, ha⟩ := hv.ray h fun j hj => (mem_zs R).1 (hs ((mem_zs R).2 hj))
  exact zs_smul hh.ne ha

omit [DecidableEq J] in
theorem card_add_one_le {v : Dual ℝ V} (hv : v ≠ 0) {S : Finset J} (hS : S ⊆ zs R v)
    (hL : LI R S) : S.card + 1 ≤ finrank ℝ V := by
  have h1 := finrank_ann R hL
  have h2 : 0 < finrank ℝ (ann R S) := Nat.pos_of_ne_zero fun h => hv (by
    have h3 : v ∈ ann R S := (mem_ann R).2 fun j hj => (mem_zs R).1 (hS hj)
    rwa [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at h3)
  omega

omit [DecidableEq J] in
theorem ann_line {v : Dual ℝ V} (hv : v ≠ 0) {S : Finset J} (hS : S ⊆ zs R v)
    (hL : LI R S) (hc : S.card + 1 = finrank ℝ V) {y : Dual ℝ V}
    (hy : ∀ j ∈ S, y (R j) = 0) : ∃ a : ℝ, y = a • v := by
  have h1 := finrank_ann R hL
  have h2 : finrank ℝ (ann R S) = 1 := by omega
  let v' : ann R S := ⟨v, (mem_ann R).2 fun j hj => (mem_zs R).1 (hS hj)⟩
  have hv' : v' ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v' hv').1 h2 ⟨y, (mem_ann R).2 hy⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

omit [DecidableEq J] in
theorem ann_plane {v d : Dual ℝ V} (hv : v ≠ 0) {S : Finset J} (hS : S ⊆ zs R v)
    (hL : LI R S) (hc : S.card + 2 = finrank ℝ V) (hd : ∀ j ∈ S, d (R j) = 0)
    (hdv : ∀ a : ℝ, d ≠ a • v) {y : Dual ℝ V} (hy : ∀ j ∈ S, y (R j) = 0) :
    ∃ x z : ℝ, y = x • d + z • v := by
  have h1 := finrank_ann R hL
  have hli : LinearIndependent ℝ ![v, d] :=
    (LinearIndependent.pair_iff' hv).2 fun a h => hdv a h.symm
  have h2 := finrank_span_eq_card hli
  have hle : Submodule.span ℝ (Set.range ![v, d]) ≤ ann R S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (mem_ann R).2 fun j hj => (mem_zs R).1 (hS hj)
    · exact (mem_ann R).2 hd
  have h3 := Submodule.eq_of_le_of_finrank_eq hle (by simp only [Fintype.card_fin] at h2; omega)
  have h4 : y ∈ Submodule.span ℝ (Set.range ![v, d]) := h3 ▸ (mem_ann R).2 hy
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at h4
  obtain ⟨z, x, h⟩ := h4
  exact ⟨x, z, by rw [← h, add_comm]⟩

omit [DecidableEq J] in
/-- A second direction. -/
theorem exists_dir {v : Dual ℝ V} {S : Finset J} (hL : LI R S)
    (hc : S.card + 2 ≤ finrank ℝ V) : ∃ d : Dual ℝ V, (∀ j ∈ S, d (R j) = 0) ∧
      ∀ a : ℝ, d ≠ a • v := by
  by_contra h
  push Not at h
  have h1 := finrank_ann R hL
  have hle : ann R S ≤ Submodule.span ℝ {v} := fun d hd => by
    obtain ⟨a, ha⟩ := h d ((mem_ann R).1 hd)
    exact Submodule.mem_span_singleton.2 ⟨a, ha.symm⟩
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_span_finset_le_card (R := ℝ) ({v} : Finset (Dual ℝ V))
  rw [coe_singleton, card_singleton, Set.finrank] at h3
  omega

/-! ### Generic levels -/

variable (R)

/-- Rows that attain their levels together are independent. -/
def GenB (b : J → ℝ) : Prop :=
  ∀ S : Finset J, (∃ y : Dual ℝ V, ∀ j ∈ S, y (R j) = b j) → LI R S

theorem exists_genB : ∃ b : J → ℝ, GenB R b := by
  classical
  let p : Finset J → Submodule ℝ (J → ℝ) := fun S =>
    { carrier := {b | ∃ y : Dual ℝ V, ∀ j ∈ S, y (R j) = b j}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y + z, fun j hj => by simp [hy j hj, hz j hj]⟩
      zero_mem' := ⟨0, fun j _ => by simp⟩
      smul_mem' := by
        rintro c b ⟨y, hy⟩
        exact ⟨c • y, fun j hj => by simp [hy j hj]⟩ }
  obtain ⟨b, _, hb⟩ := exists_generic (univ.filter fun S : Finset J => ¬ LI R S) p (by
    intro S hS htop
    refine (mem_filter.1 hS).2 (linearIndepOn_finset_iff.2 fun g hg i hi => ?_)
    obtain ⟨y, hy⟩ : (Pi.single i 1 : J → ℝ) ∈ p S := htop ▸ trivial
    have h1 := congrArg y hg
    rw [map_sum, map_zero, sum_eq_single i] at h1
    · simpa [hy i hi] using h1
    · intro j hj hji
      simp [hy j hj, Pi.single_eq_of_ne hji]
    · exact fun h => absurd hi h)
  refine ⟨b, fun S hS => ?_⟩
  by_contra h
  exact hb S (mem_filter.2 ⟨mem_univ _, h⟩) hS

/-- `β` is selected at the zero set `Z`. -/
def Sel (b : J → ℝ) (Z β : Finset J) : Prop :=
  β ⊆ Z ∧ β.card + 1 = finrank ℝ V ∧
    ∃ y : Dual ℝ V, (∀ j ∈ β, y (R j) = b j) ∧ ∀ j ∈ Z, b j ≤ y (R j)

variable {R}

theorem exists_sel {x0 : Dual ℝ V} (h0 : ∀ j, 0 < x0 (R j)) {b : J → ℝ} (hb : GenB R b)
    {v : Dual ℝ V} (hv : IsRay R v) : ∃ β, Sel R b (zs R v) β := by
  classical
  have key : ∀ m : ℕ, ∀ y : Dual ℝ V, (∀ j ∈ zs R v, b j ≤ y (R j)) →
      ((zs R v).filter fun j => y (R j) = b j).card + m + 1 = finrank ℝ V →
      ∃ β, Sel R b (zs R v) β := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro y hy hm
      set T := (zs R v).filter fun j => y (R j) = b j with hT
      have hTL : LI R T := hb T ⟨y, fun j hj => (mem_filter.1 hj).2⟩
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact ⟨T, filter_subset _ _, by omega, y, fun j hj => (mem_filter.1 hj).2, hy⟩
      obtain ⟨d, hd, hdv⟩ : ∃ d : Dual ℝ V, (∀ j ∈ T, d (R j) = 0) ∧
          ∃ j ∈ zs R v, d (R j) < 0 := by
        obtain ⟨d, hd, hdv⟩ := exists_dir (v := v) hTL (by omega)
        obtain ⟨j, hj, hne⟩ : ∃ j ∈ zs R v, d (R j) ≠ 0 := by
          by_contra h
          push Not at h
          obtain ⟨a, ha⟩ := hv.ray d fun j hj => h j ((mem_zs R).2 hj)
          exact hdv a ha
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨d, hd, j, hj, h⟩
        · exact ⟨-d, fun i hi => by simp [hd i hi], j, hj, by simpa using h⟩
      obtain ⟨k, hk, hmin⟩ := ((zs R v).filter fun j => d (R j) < 0).exists_min_image
        (fun j => (y (R j) - b j) / -d (R j))
        (by obtain ⟨j, h1, h2⟩ := hdv; exact ⟨j, mem_filter.2 ⟨h1, h2⟩⟩)
      obtain ⟨hkz, hkd⟩ := mem_filter.1 hk
      set x := (y (R k) - b k) / -d (R k) with hx
      have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.2 (hy k hkz)) (by linarith)
      have hxk : x * -d (R k) = y (R k) - b k := div_mul_cancel₀ _ (by linarith : -d (R k) ≠ 0)
      have hfeas : ∀ j ∈ zs R v, b j ≤ (y + x • d) (R j) := by
        intro j hj
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases le_or_gt 0 (d (R j)) with h | h
        · linarith [hy j hj, mul_nonneg hx0 h]
        · have h1 := hmin j (mem_filter.2 ⟨hj, h⟩)
          have h2 := (le_div_iff₀ (by linarith : 0 < -d (R j))).1 h1
          linarith
      have hkT : k ∉ T := fun h => by linarith [hd k h]
      have hsub : insert k T ⊆ (zs R v).filter fun j => (y + x • d) (R j) = b j := by
        intro j hj
        simp only [mem_filter, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases mem_insert.1 hj with rfl | hj
        · exact ⟨hkz, by linarith⟩
        · exact ⟨(mem_filter.1 hj).1, by rw [hd j hj, (mem_filter.1 hj).2]; ring⟩
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hkT] at h1
      have h2 : ((zs R v).filter fun j => (y + x • d) (R j) = b j).card + 1 ≤ finrank ℝ V :=
        card_add_one_le hv.ne (filter_subset _ _)
          (hb _ ⟨y + x • d, fun j hj => (mem_filter.1 hj).2⟩)
      exact ih (finrank ℝ V - 1 -
        ((zs R v).filter fun j => (y + x • d) (R j) = b j).card) (by omega) _ hfeas (by omega)
  let y : Dual ℝ V := (∑ i, |b i| / x0 (R i)) • x0
  have hy : ∀ j ∈ zs R v, b j ≤ y (R j) := by
    intro j _
    have h1 : |b j| / x0 (R j) ≤ ∑ i, |b i| / x0 (R i) :=
      single_le_sum (f := fun i => |b i| / x0 (R i))
        (fun i _ => div_nonneg (abs_nonneg _) (h0 i).le) (mem_univ j)
    have h2 := (div_le_iff₀ (h0 j)).1 h1
    simp only [y, LinearMap.smul_apply, smul_eq_mul]
    linarith [le_abs_self (b j)]
  have h1 := card_add_one_le hv.ne (filter_subset (fun j => y (R j) = b j) (zs R v))
    (hb _ ⟨y, fun j hj => (mem_filter.1 hj).2⟩)
  exact key (finrank ℝ V - 1 - ((zs R v).filter fun j => y (R j) = b j).card) y hy (by omega)

theorem Sel.li {b : J → ℝ} (hb : GenB R b) {Z β : Finset J} (h : Sel R b Z β) : LI R β :=
  let ⟨_, _, y, hy, _⟩ := h
  hb β ⟨y, hy⟩

/-- A selected set determines the zero set. -/
theorem Sel.unique {b : J → ℝ} (hb : GenB R b) {v w : Dual ℝ V} (hv : v ≠ 0) (hw : w ≠ 0)
    {β : Finset J} (h1 : Sel R b (zs R v) β) (h2 : β ⊆ zs R w) : zs R w = zs R v := by
  obtain ⟨a, ha⟩ := ann_line hv h1.1 (h1.li hb) h1.2.1 fun j hj => (mem_zs R).1 (h2 hj)
  exact zs_smul hw ha

end NineSites.Sep
