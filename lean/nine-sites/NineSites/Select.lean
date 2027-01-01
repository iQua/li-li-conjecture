import NineSites.Threshold
import NineSites.Walk

set_option autoImplicit false

/-!
# Selections at a set of rows

For generic levels `b` the polyhedron of the `y` with `b j ≤ y j` for `j ∈ Z` is simple. Its
vertices, written as sets of tight rows, are the sets selected at `Z`; `slc E b Z` is their sum
modulo two. `bd_slc` says that the boundary of this chain is the sum of the selections at the
rays of the cone `(E, Z)`. All of this holds for every set `Z` of rows.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

/-! ### Ranks -/

omit [Fintype J] [DecidableEq J] in
/-- Rank and dimension of the face. -/
theorem dim_face_add {τ : Finset J} (h : τ ⊆ W) : dim (face E τ) W + dim E τ = dim E W := by
  let f : (W → ℝ) →ₗ[ℝ] (τ → ℝ) := LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, h j.2⟩
  have hf : (E.map (res W)).map f = E.map (res τ) := by rw [← Submodule.map_comp]; rfl
  let g := f.domRestrict (E.map (res W))
  have hr : LinearMap.range g = E.map (res τ) := by rw [LinearMap.range_domRestrict, hf]
  have hk : (LinearMap.ker g).map (E.map (res W)).subtype = (face E τ).map (res W) := by
    ext x
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, hz, rfl⟩
      exact ⟨y, mem_face.2 ⟨hy, fun j hj => congrFun (LinearMap.mem_ker.1 hz) ⟨j, hj⟩⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨res W y, Submodule.mem_map_of_mem hy.1⟩,
        LinearMap.mem_ker.2 (funext fun j => hy.2 j.val j.2), rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := Submodule.finrank_map_subtype_eq (E.map (res W)) (LinearMap.ker g)
  rw [hr, ← h2, hk] at h1
  rw [add_comm]; exact h1

omit [Fintype J] [DecidableEq J] in
theorem dim_le_of_subset {τ : Finset J} (h : τ ⊆ W) : dim E τ ≤ dim E W := by
  have := dim_face_add (E := E) h; omega

omit [Fintype J] [DecidableEq J] in
theorem dim_eq_zero {Z : Finset J} : dim E Z = 0 ↔ ∀ y ∈ E, ∀ j ∈ Z, y j = 0 := by
  rw [dim, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · exact fun h y hy j hj => congrFun (h _ (Submodule.mem_map_of_mem hy)) ⟨j, hj⟩
  · rintro h _ ⟨y, hy, rfl⟩
    exact funext fun j => h y hy j.val j.2

omit [Fintype J] [DecidableEq J] in
theorem dim_le_card (Z : Finset J) : dim E Z ≤ Z.card := by
  refine (Submodule.finrank_le _).trans ?_
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe]

omit [Fintype J] [DecidableEq J] in
/-- Rows of full rank decide about all rows. -/
theorem zero_of_dim {τ Z : Finset J} (h : τ ⊆ Z) (hd : dim E τ = dim E Z) {y : J → ℝ}
    (hy : y ∈ E) (h0 : ∀ j ∈ τ, y j = 0) : ∀ j ∈ Z, y j = 0 := by
  have h1 := dim_face_add (E := E) h
  exact dim_eq_zero.1 (by omega) y (mem_face.2 ⟨hy, h0⟩)

omit [Fintype J] [DecidableEq J] in
/-- A direction when the rank is smaller. -/
theorem exists_dir {τ Z : Finset J} (h : τ ⊆ Z) (hd : dim E τ < dim E Z) :
    ∃ d ∈ E, (∀ j ∈ τ, d j = 0) ∧ ∃ j ∈ Z, d j ≠ 0 := by
  have h1 := dim_face_add (E := E) h
  by_contra hn
  push Not at hn
  have : dim (face E τ) Z = 0 := dim_eq_zero.2 fun y hy j hj => hn y hy.1 hy.2 j hj
  omega

omit [Fintype J] [DecidableEq J] in
/-- One direction when the rank is smaller by one. -/
theorem line_of_dim {τ Z : Finset J} (h : τ ⊆ Z) (hd : dim E τ + 1 = dim E Z) {d : J → ℝ}
    (hdE : d ∈ E) (hd0 : ∀ j ∈ τ, d j = 0) (hne : ∃ j ∈ Z, d j ≠ 0) {y : J → ℝ} (hy : y ∈ E)
    (hy0 : ∀ j ∈ τ, y j = 0) : ∃ a : ℝ, ∀ j ∈ Z, y j = a * d j := by
  have h1 := dim_face_add (E := E) h
  have h2 : finrank ℝ ((face E τ).map (res Z)) = 1 := by
    change dim (face E τ) Z = 1; omega
  let v : (face E τ).map (res Z) := ⟨res Z d, Submodule.mem_map_of_mem (mem_face.2 ⟨hdE, hd0⟩)⟩
  have hv : v ≠ 0 := fun h0 => by
    obtain ⟨j, hj, hne⟩ := hne
    exact hne (congrFun (congrArg Subtype.val h0) ⟨j, hj⟩)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h2
    ⟨res Z y, Submodule.mem_map_of_mem (mem_face.2 ⟨hy, hy0⟩)⟩
  exact ⟨a, fun j hj => (congrFun (congrArg Subtype.val ha) ⟨j, hj⟩).symm⟩

/-! ### Generic levels -/

/-- Rows that attain their levels together are independent. -/
def Gnr (E : Submodule ℝ (J → ℝ)) (b : J → ℝ) : Prop :=
  ∀ τ : Finset J, (∃ y ∈ E, ∀ j ∈ τ, y j = b j) → dim E τ = τ.card

theorem exists_gnr (E : Submodule ℝ (J → ℝ)) : ∃ b, Gnr E b := by
  classical
  let p : Finset J → Submodule ℝ (J → ℝ) := fun S =>
    { carrier := {b | ∃ y ∈ E, ∀ j ∈ S, y j = b j}
      add_mem' := by
        rintro a b ⟨y, hyE, hy⟩ ⟨z, hzE, hz⟩
        exact ⟨y + z, E.add_mem hyE hzE, fun j hj => by simp [hy j hj, hz j hj]⟩
      zero_mem' := ⟨0, E.zero_mem, fun j _ => by simp⟩
      smul_mem' := by
        rintro c b ⟨y, hyE, hy⟩
        exact ⟨c • y, E.smul_mem c hyE, fun j hj => by simp [hy j hj]⟩ }
  obtain ⟨b, _, hb⟩ := exists_generic (univ.filter fun S : Finset J => dim E S ≠ S.card) p (by
    intro S hS htop
    refine (mem_filter.1 hS).2 ?_
    have h1 : E.map (res S) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      obtain ⟨y, hyE, hy⟩ : (fun j => if h : j ∈ S then f ⟨j, h⟩ else 0) ∈ p S := htop ▸ trivial
      refine ⟨y, hyE, funext fun j => ?_⟩
      rw [res_apply, hy j.val j.2]
      exact dite_eq_left j.2
    rw [dim, h1, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe])
  refine ⟨b, fun S hS => ?_⟩
  by_contra h
  exact hb S (mem_filter.2 ⟨mem_univ _, h⟩) hS

/-- `β` is selected at the set `Z` of rows. -/
structure Slc (E : Submodule ℝ (J → ℝ)) (b : J → ℝ) (Z β : Finset J) : Prop where
  sub : β ⊆ Z
  card : β.card = dim E Z
  sol : ∃ y ∈ E, (∀ j ∈ β, y j = b j) ∧ ∀ j ∈ Z, b j ≤ y j

variable {b : J → ℝ}

omit [Fintype J] [DecidableEq J] in
theorem Slc.dim_eq (hb : Gnr E b) {Z β : Finset J} (h : Slc E b Z β) : dim E β = dim E Z := by
  obtain ⟨y, hy, h1, -⟩ := h.sol
  rw [hb β ⟨y, hy, h1⟩, h.card]

omit [Fintype J] [DecidableEq J] in
/-- A member that vanishes on a selected set vanishes on all rows. -/
theorem Slc.zero (hb : Gnr E b) {Z β : Finset J} (h : Slc E b Z β) {y : J → ℝ} (hy : y ∈ E)
    (h0 : ∀ j ∈ β, y j = 0) : ∀ j ∈ Z, y j = 0 :=
  zero_of_dim h.sub (h.dim_eq hb) hy h0

omit [Fintype J] in
theorem exists_slc {x0 : J → ℝ} (hx0 : x0 ∈ E) (hb : Gnr E b) {Z : Finset J}
    (h0 : ∀ j ∈ Z, 0 < x0 j) : ∃ β, Slc E b Z β := by
  classical
  have key : ∀ m : ℕ, ∀ y ∈ E, (∀ j ∈ Z, b j ≤ y j) →
      (Z.filter fun j => y j = b j).card + m = dim E Z → ∃ β, Slc E b Z β := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro y hyE hy hm
      set T := Z.filter fun j => y j = b j with hT
      have hTZ : T ⊆ Z := filter_subset _ _
      have hTL : dim E T = T.card := hb T ⟨y, hyE, fun j hj => (mem_filter.1 hj).2⟩
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact ⟨T, hTZ, by omega, y, hyE, fun j hj => (mem_filter.1 hj).2, hy⟩
      obtain ⟨d, hdE, hd, hdv⟩ : ∃ d ∈ E, (∀ j ∈ T, d j = 0) ∧ ∃ j ∈ Z, d j < 0 := by
        obtain ⟨d, hdE, hd, j, hj, hne⟩ := exists_dir (E := E) hTZ (by omega)
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨d, hdE, hd, j, hj, h⟩
        · exact ⟨-d, E.neg_mem hdE, fun i hi => by simp [hd i hi], j, hj, by simpa using h⟩
      obtain ⟨k, hk, hmin⟩ := (Z.filter fun j => d j < 0).exists_min_image
        (fun j => (y j - b j) / -d j)
        (by obtain ⟨j, h1, h2⟩ := hdv; exact ⟨j, mem_filter.2 ⟨h1, h2⟩⟩)
      obtain ⟨hkz, hkd⟩ := mem_filter.1 hk
      set x := (y k - b k) / -d k with hx
      have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.2 (hy k hkz)) (by linarith)
      have hxk : x * -d k = y k - b k := div_mul_cancel₀ _ (by linarith : -d k ≠ 0)
      have hE' : y + x • d ∈ E := E.add_mem hyE (E.smul_mem x hdE)
      have hfeas : ∀ j ∈ Z, b j ≤ (y + x • d) j := by
        intro j hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt 0 (d j) with h | h
        · linarith [hy j hj, mul_nonneg hx0 h]
        · have h1 := hmin j (mem_filter.2 ⟨hj, h⟩)
          have h2 := (le_div_iff₀ (by linarith : 0 < -d j)).1 h1
          linarith
      have hkT : k ∉ T := fun h => by linarith [hd k h]
      have hsub : insert k T ⊆ Z.filter fun j => (y + x • d) j = b j := by
        intro j hj
        simp only [mem_filter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases mem_insert.1 hj with rfl | hj
        · exact ⟨hkz, by linarith⟩
        · exact ⟨(mem_filter.1 hj).1, by rw [hd j hj, (mem_filter.1 hj).2]; ring⟩
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hkT] at h1
      have h2 : (Z.filter fun j => (y + x • d) j = b j).card ≤ dim E Z := by
        rw [← hb _ ⟨y + x • d, hE', fun j hj => (mem_filter.1 hj).2⟩]
        exact dim_le_of_subset (filter_subset _ _)
      exact ih (dim E Z - (Z.filter fun j => (y + x • d) j = b j).card) (by omega) _ hE' hfeas
        (by omega)
  let y : J → ℝ := (∑ i ∈ Z, |b i| / x0 i) • x0
  have hyE : y ∈ E := E.smul_mem _ hx0
  have hy : ∀ j ∈ Z, b j ≤ y j := by
    intro j hj
    have h1 : |b j| / x0 j ≤ ∑ i ∈ Z, |b i| / x0 i :=
      single_le_sum (f := fun i => |b i| / x0 i)
        (fun i hi => div_nonneg (abs_nonneg _) (h0 i hi).le) hj
    have h2 := (div_le_iff₀ (h0 j hj)).1 h1
    simp only [y, Pi.smul_apply, smul_eq_mul]
    linarith [le_abs_self (b j)]
  have h1 : (Z.filter fun j => y j = b j).card ≤ dim E Z := by
    rw [← hb _ ⟨y, hyE, fun j hj => (mem_filter.1 hj).2⟩]
    exact dim_le_of_subset (filter_subset _ _)
  exact key (dim E Z - (Z.filter fun j => y j = b j).card) y hyE hy (by omega)

/-! ### The boundary of a selection -/

open Classical in
/-- The sum of the sets selected at `Z`. -/
noncomputable def slc (E : Submodule ℝ (J → ℝ)) (b : J → ℝ) (Z : Finset J) : Chain J :=
  fun β => if Slc E b Z β then 1 else 0

open Classical in
/-- The sum of the selections at those rays of `(E, W)` whose zero sets are in `K`. -/
noncomputable def cha (E : Submodule ℝ (J → ℝ)) (b : J → ℝ) (W : Finset J) (K : Set (Finset J)) :
    Chain J :=
  fun β => if ∃ v, Ray E W v ∧ zset W v ∈ K ∧ Slc E b (zset W v) β then 1 else 0

omit [Fintype J] [DecidableEq J] in
theorem cha_ne {K : Set (Finset J)} {β : Finset J} (h : cha E b W K β ≠ 0) :
    ∃ v, Ray E W v ∧ zset W v ∈ K ∧ Slc E b (zset W v) β := by
  by_contra hn; exact h (ite_eq_right hn)

omit [Fintype J] [DecidableEq J] in
theorem cha_one {K : Set (Finset J)} {β : Finset J} {v : J → ℝ} (h1 : Ray E W v)
    (h2 : zset W v ∈ K) (h3 : Slc E b (zset W v) β) : cha E b W K β = 1 :=
  ite_eq_left ⟨v, h1, h2, h3⟩

omit [Fintype J] [DecidableEq J] in
theorem cha_zero {K : Set (Finset J)} {β : Finset J}
    (h : ∀ v, Ray E W v → zset W v ∈ K → ¬ Slc E b (zset W v) β) : cha E b W K β = 0 :=
  ite_eq_right fun ⟨v, h1, h2, h3⟩ => h v h1 h2 h3

omit [Fintype J] [DecidableEq J] in
/-- A set selected at a ray and tight at another nonzero member determines the zero set. -/
theorem Slc.eq (hb : Gnr E b) {v w : J → ℝ} (hv : Ray E W v) (hw : w ∈ E) (hw0 : ∃ j ∈ W, w j ≠ 0)
    {β : Finset J} (h : Slc E b (zset W v) β) (hβ : ∀ j ∈ β, w j = 0) : zset W w = zset W v := by
  obtain ⟨a, ha⟩ := hv.ray w hw fun j hj h0 => h.zero hb hw hβ j (mem_zset.2 ⟨hj, h0⟩)
  exact zset_of_mul hw0 ha

omit [Fintype J] [DecidableEq J] in
theorem Slc.eq_ray (hb : Gnr E b) {v w : J → ℝ} (hv : Ray E W v) (hw : Ray E W w)
    {β : Finset J} (h : Slc E b (zset W v) β) (hβ : β ⊆ zset W w) : zset W w = zset W v :=
  h.eq hb hv hw.mem hw.ne fun j hj => (mem_zset.1 (hβ hj)).2

/-- **The boundary of a selection** consists of the selections at the rays. -/
theorem bd_slc (hb : Gnr E b) (Z : Finset J) :
    bd (slc E b Z) = cha E b Z Set.univ := by
  classical
  funext τ
  by_cases hτ : τ ⊆ Z ∧ τ.card + 1 = dim E Z ∧ ∃ y ∈ E, ∀ j ∈ τ, y j = b j
  swap
  · -- nothing is counted
    rw [cha_zero, bd]
    · refine sum_eq_zero fun j hj => ite_eq_right fun h => hτ ?_
      obtain ⟨y, hy, h1, -⟩ := h.sol
      have h2 := h.card
      rw [card_insert_of_notMem (mem_compl.1 hj)] at h2
      exact ⟨(subset_insert _ _).trans h.sub, h2, y, hy, fun i hi => h1 i (mem_insert_of_mem hi)⟩
    · intro v hv _ h
      obtain ⟨y, hy, h1, -⟩ := h.sol
      have := dim_tangent hv
      exact hτ ⟨h.sub.trans (zset_subset _ _), by rw [h.card]; exact this, y, hy, h1⟩
  obtain ⟨hτZ, hc, y0, hy0E, hy0⟩ := hτ
  have hL : dim E τ = τ.card := hb τ ⟨y0, hy0E, hy0⟩
  obtain ⟨d, hdE, hd, hne⟩ := exists_dir (E := E) hτZ (by omega)
  have hline := fun {y : J → ℝ} (hy : y ∈ E) (h : ∀ j ∈ τ, y j = 0) =>
    line_of_dim (E := E) hτZ (by omega) hdE hd hne hy h
  have hs : Simple (Z \ τ) d fun j => y0 j - b j := by
    have hE' : ∀ x : ℝ, y0 + x • d ∈ E := fun x => E.add_mem hy0E (E.smul_mem x hdE)
    refine ⟨fun i hi j hj hij x h1 h2 => ?_, fun i hi hdi hbi => ?_⟩
    · obtain ⟨hiv, hiτ⟩ := mem_sdiff.1 hi
      obtain ⟨hjv, hjτ⟩ := mem_sdiff.1 hj
      have h3 := hb (insert i (insert j τ)) ⟨y0 + x • d, hE' x, fun k hk => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases mem_insert.1 hk with rfl | hk
        · linarith
        rcases mem_insert.1 hk with rfl | hk
        · linarith
        · rw [hd k hk, hy0 k hk]; ring⟩
      have h4 := dim_le_of_subset (E := E) (insert_subset hiv (insert_subset hjv hτZ))
      rw [h3, card_insert_of_notMem (by simp [hij, hiτ]), card_insert_of_notMem hjτ] at h4
      omega
    · obtain ⟨hiv, hiτ⟩ := mem_sdiff.1 hi
      have h3 := hb (insert i τ) ⟨y0, hy0E, fun k hk => by
        rcases mem_insert.1 hk with rfl | hk
        · linarith
        · exact hy0 k hk⟩
      rw [card_insert_of_notMem hiτ] at h3
      obtain ⟨j, hj, hj'⟩ := hne
      exact hj' (zero_of_dim (insert_subset hiv hτZ) (by omega) hdE (fun k hk => by
        rcases mem_insert.1 hk with rfl | hk
        · exact hdi
        · exact hd k hk) j hj)
  -- the selected sets that contain `τ` are the endpoints
  have hiff : ∀ j ∈ Z \ τ, Slc E b Z (insert j τ) ↔ ∃ x, d j * x + (y0 j - b j) = 0 ∧
      Feas (Z \ τ) d (fun j => y0 j - b j) x := by
    intro j hj
    obtain ⟨hjv, hjτ⟩ := mem_sdiff.1 hj
    constructor
    · rintro ⟨-, -, y, hyE, hy, hyZ⟩
      obtain ⟨x, hx⟩ := hline (E.sub_mem hyE hy0E) fun k hk => by
        rw [Pi.sub_apply, hy k (mem_insert_of_mem hk), hy0 k hk, sub_self]
      simp only [Pi.sub_apply] at hx
      refine ⟨x, ?_, fun k hk => ?_⟩
      · have h1 := hx j hjv
        rw [hy j (mem_insert_self _ _)] at h1
        linarith
      · have h1 := hx k (mem_sdiff.1 hk).1
        have h2 := hyZ k (mem_sdiff.1 hk).1
        simp only
        linarith
    · rintro ⟨x, h1, h2⟩
      refine ⟨insert_subset hjv hτZ, by rw [card_insert_of_notMem hjτ, hc], y0 + x • d,
        E.add_mem hy0E (E.smul_mem x hdE), fun k hk => ?_, fun k hk => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases mem_insert.1 hk with rfl | hk
        · linarith
        · rw [hd k hk, hy0 k hk]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hkτ : k ∈ τ
        · rw [hd k hkτ, hy0 k hkτ]; simp
        · have := h2 k (mem_sdiff.2 ⟨hk, hkτ⟩)
          simp only at this
          linarith
  have hcount : bd (slc E b Z) τ = ((ends (Z \ τ) d fun j => y0 j - b j).card : ZMod 2) := by
    have hsub : Z \ τ ⊆ τᶜ := fun j hj => mem_compl.2 (mem_sdiff.1 hj).2
    rw [ends, card_filter, Nat.cast_sum, bd, ← sum_subset hsub]
    · refine sum_congr rfl fun j hj => ?_
      by_cases h : Slc E b Z (insert j τ)
      · rw [slc, ite_eq_left h, ite_eq_left ((hiff j hj).1 h), Nat.cast_one]
      · rw [slc, ite_eq_right h, ite_eq_right (fun h' => h ((hiff j hj).2 h')), Nat.cast_zero]
    · intro j hj hjn
      exact ite_eq_right fun h =>
        hjn (mem_sdiff.2 ⟨h.sub (mem_insert_self _ _), mem_compl.1 hj⟩)
  rw [hcount, card_ends hs]
  -- one sign only, when there is a ray
  have ray_case : ∀ t, Ray E Z t → (∀ j ∈ τ, t j = 0) → ∃ a : ℝ, a ≠ 0 ∧ ∀ j ∈ Z, t j = a * d j := by
    intro t ht h
    obtain ⟨a, ha⟩ := hline ht.mem h
    refine ⟨a, ?_, ha⟩
    rintro rfl
    obtain ⟨j, hj, hj'⟩ := ht.ne
    exact hj' (by rw [ha j hj, zero_mul])
  have mkray : ∀ t ∈ E, (∀ j ∈ τ, t j = 0) → (∃ j ∈ Z, t j ≠ 0) → (∀ j ∈ Z, 0 ≤ t j) → Ray E Z t :=
    fun t ht h0 h1 h2 => ⟨ht, h2, h1, fun y hy hz =>
      line_of_dim (E := E) hτZ (by omega) ht h0 h1 hy fun j hj => hz j (hτZ hj) (h0 j hj)⟩
  have hfe : ∀ t, Ray E Z t → (∀ j ∈ τ, t j = 0) → (∀ j ∈ zset Z t, b j ≤ y0 j) →
      ∃ x, ∀ j ∈ Z \ τ, 0 ≤ t j * x + (y0 j - b j) := by
    intro t ht _ h
    refine ⟨∑ i ∈ Z, |y0 i - b i| / t i, fun j hj => ?_⟩
    obtain ⟨h1, -⟩ := mem_sdiff.1 hj
    rcases (ht.nonneg j h1).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_add]
      linarith [h j (mem_zset.2 ⟨h1, h2.symm⟩)]
    · have h3 : |y0 j - b j| / t j ≤ ∑ i ∈ Z, |y0 i - b i| / t i :=
        single_le_sum (f := fun i => |y0 i - b i| / t i)
          (fun i hi => div_nonneg (abs_nonneg _) (ht.nonneg i hi)) h1
      have h4 := (div_le_iff₀ h2).1 h3
      linarith [neg_abs_le (y0 j - b j)]
  have hslc : ∀ t, Ray E Z t → (∀ j ∈ τ, t j = 0) →
      (Slc E b (zset Z t) τ ↔ ∀ j ∈ zset Z t, b j ≤ y0 j) := by
    intro t ht h
    have hdt := dim_tangent ht
    have hsub : τ ⊆ zset Z t := fun j hj => mem_zset.2 ⟨hτZ hj, h j hj⟩
    constructor
    · rintro ⟨-, -, y, hyE, hy, hyZ⟩ j hj
      have := zero_of_dim hsub (by omega) (E.sub_mem hyE hy0E) (fun k hk => by
        rw [Pi.sub_apply, hy k hk, hy0 k hk, sub_self]) j hj
      rw [Pi.sub_apply] at this
      linarith [hyZ j hj]
    · exact fun h' => ⟨hsub, by omega, y0, hy0E, hy0, h'⟩
  have hτ0 : ∀ j ∈ Z, j ∈ τ ∨ j ∈ Z \ τ := fun j hj => by
    by_cases h : j ∈ τ
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.2 ⟨hj, h⟩)
  -- the ray in a direction with one sign, and the count
  have one : ∀ s : ℝ, s ≠ 0 → (∀ j ∈ Z, 0 ≤ s * d j) →
      cha E b Z Set.univ τ =
        if ∃ x, Feas (Z \ τ) d (fun j => y0 j - b j) x then 1 else 0 := by
    intro s hs0 hpos
    have ht : Ray E Z (s • d) := mkray _ (E.smul_mem s hdE) (fun j hj => by simp [hd j hj])
      (by obtain ⟨j, hj, h⟩ := hne; exact ⟨j, hj, mul_ne_zero hs0 h⟩) hpos
    have ht0 : ∀ j ∈ τ, (s • d) j = 0 := fun j hj => by simp [hd j hj]
    by_cases hf : ∃ x, Feas (Z \ τ) d (fun j => y0 j - b j) x
    · rw [ite_eq_left hf]
      refine cha_one ht trivial ((hslc _ ht ht0).2 fun j hj => ?_)
      obtain ⟨x, hx⟩ := hf
      obtain ⟨hjZ, h0⟩ := mem_zset.1 hj
      have h0 : d j = 0 := (mul_eq_zero.1 h0).resolve_left hs0
      rcases hτ0 j hjZ with h | h
      · exact (hy0 j h).ge
      · have := hx j h
        simp only [h0, zero_mul, zero_add] at this
        linarith
    · rw [ite_eq_right hf]
      refine cha_zero fun t ht' _ hsl => hf ?_
      have h1 : ∀ j ∈ τ, t j = 0 := fun j hj => (mem_zset.1 (hsl.sub hj)).2
      obtain ⟨a, -, ha⟩ := ray_case t ht' h1
      obtain ⟨x, hx⟩ := hfe t ht' h1 ((hslc t ht' h1).1 hsl)
      exact ⟨a * x, fun j hj => by
        have := hx j hj
        rw [ha j (mem_sdiff.1 hj).1] at this
        simp only
        linarith⟩
  by_cases hp : ∃ j ∈ Z \ τ, 0 < d j <;> by_cases hn : ∃ j ∈ Z \ τ, d j < 0
  · -- both signs: no ray
    rw [ite_eq_left hp, ite_eq_left hn, cha_zero]
    · split_ifs
      · decide
      · rfl
    · intro t ht _ hsl
      obtain ⟨a, ha0, ha⟩ := ray_case t ht fun j hj => (mem_zset.1 (hsl.sub hj)).2
      obtain ⟨i, hi, hi'⟩ := hp
      obtain ⟨k, hk, hk'⟩ := hn
      have h1 := ht.nonneg i (mem_sdiff.1 hi).1
      have h2 := ht.nonneg k (mem_sdiff.1 hk).1
      rw [ha i (mem_sdiff.1 hi).1] at h1
      rw [ha k (mem_sdiff.1 hk).1] at h2
      rcases lt_or_gt_of_ne ha0 with h | h
      · linarith [mul_neg_of_neg_of_pos h hi']
      · linarith [mul_neg_of_pos_of_neg h hk']
  · rw [ite_eq_left hp, ite_eq_right hn, one 1 one_ne_zero fun j hj => ?_]
    · split_ifs <;> simp
    · push Not at hn
      rw [one_mul]
      rcases hτ0 j hj with h | h
      · exact (hd j h).ge
      · exact hn j h
  · rw [ite_eq_right hp, ite_eq_left hn, one (-1) (by norm_num) fun j hj => ?_]
    · split_ifs <;> simp
    · push Not at hp
      rcases hτ0 j hj with h | h
      · rw [hd j h]; simp
      · linarith [hp j h]
  · exfalso
    push Not at hp hn
    obtain ⟨j, hj, h⟩ := hne
    rcases hτ0 j hj with h' | h'
    · exact h (hd j h')
    · exact h (le_antisymm (hp j h') (hn j h'))

end NineSites.Cone
