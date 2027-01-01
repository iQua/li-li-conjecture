import NineSites.Local

set_option autoImplicit false

/-!
# Walking from ray to ray, up to symmetry

`Cand E W Z y`: `y` is a nonzero nonnegative member with zero set `Z`. `Perms` is a group of row
permutations that preserve `E` and `W`.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

structure Cand (E : Submodule ℝ (J → ℝ)) (W Z : Finset J) (y : J → ℝ) : Prop where
  mem : y ∈ E
  nonneg : ∀ j ∈ W, 0 ≤ y j
  ne : ∃ j ∈ W, y j ≠ 0
  zero : zset W y = Z

omit [Fintype J] [DecidableEq J] in
theorem Ray.cand {y : J → ℝ} (h : Ray E W y) : Cand E W (zset W y) y :=
  ⟨h.mem, h.nonneg, h.ne, rfl⟩

omit [Fintype J] [DecidableEq J] in
theorem Cand.sub {Z : Finset J} {y : J → ℝ} (h : Cand E W Z y) : Z ⊆ W := h.zero ▸ zset_subset W y

omit [Fintype J] [DecidableEq J] in
/-- The zero set decides which members are rays. -/
theorem Ray.of_zero {x y : J → ℝ} (hx : Ray E W x) (hy : Cand E W (zset W x) y) : Ray E W y := by
  obtain ⟨a, ha⟩ := hx.ray y hy.mem fun j hj h0 =>
    (mem_zset.1 (hy.zero.symm ▸ mem_zset.2 ⟨hj, h0⟩ : j ∈ zset W y)).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj, hne⟩ := hy.ne
    exact hne (by rw [ha j hj, zero_mul])
  refine ⟨hy.mem, hy.nonneg, hy.ne, fun w hw h0 => ?_⟩
  obtain ⟨b, hb⟩ := hx.ray w hw fun j hj h => h0 j hj (by rw [ha j hj, h, mul_zero])
  exact ⟨b / a, fun j hj => by rw [hb j hj, ha j hj]; field_simp⟩

/-- The rows of the zero set have a smaller dimension. If it is smaller by one only, this is a
ray. -/
theorem Cand.dim {x : J → ℝ} {Z : Finset J} (hx : Cand E W Z x) :
    dim E Z + 1 ≤ dim E W ∧ (dim E Z + 1 = dim E W → Ray E W x) := by
  obtain rfl := hx.zero
  let f : (W → ℝ) →ₗ[ℝ] (zset W x → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun j => ⟨j.val, zset_subset W x j.2⟩
  have hf : (E.map (res W)).map f = E.map (res (zset W x)) := by
    rw [← Submodule.map_comp]; rfl
  let g := f.domRestrict (E.map (res W))
  have hr : LinearMap.range g = E.map (res (zset W x)) := by
    rw [LinearMap.range_domRestrict, hf]
  have hxm : res W x ∈ E.map (res W) := Submodule.mem_map_of_mem hx.mem
  set v : E.map (res W) := ⟨res W x, hxm⟩ with hv
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨j, hj, hne⟩ := hx.ne
    exact hne (congrFun (congrArg Subtype.val h) ⟨j, hj⟩)
  have hvk : v ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker]; exact funext fun j => (mem_zset.1 j.2).2
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hr] at h1
  have hle : Submodule.span ℝ {v} ≤ LinearMap.ker g := by
    rwa [Submodule.span_singleton_le_iff_mem]
  have h2 := Submodule.finrank_mono hle
  rw [finrank_span_singleton hv0] at h2
  have h1 : Cone.dim E (zset W x) + finrank ℝ (LinearMap.ker g) = Cone.dim E W := h1
  refine ⟨by omega, fun h3 => ⟨hx.mem, hx.nonneg, hx.ne, fun y hy h0 => ?_⟩⟩
  have h4 : Submodule.span ℝ {v} = LinearMap.ker g := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_singleton hv0]; omega)
  have h5 : (⟨res W y, Submodule.mem_map_of_mem hy⟩ : E.map (res W)) ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker]
    exact funext fun j => h0 j.val (mem_zset.1 j.2).1 (mem_zset.1 j.2).2
  rw [← h4, Submodule.mem_span_singleton] at h5
  obtain ⟨a, ha⟩ := h5
  exact ⟨a, fun j hj => (congrFun (congrArg Subtype.val ha) ⟨j, hj⟩).symm⟩

omit [Fintype J] in
/-- The neighbor in the direction `t`, when a suitable multiple of `x` is known. -/
theorem Ray.pivot_at {x t : J → ℝ} (hx : Ray E W x) (ht : Ray E (zset W x) t) {a c : ℝ}
    (hc : 0 < c) (hnn : ∀ j ∈ W, 0 ≤ c * t j - a * x j) {k : J} (hk : k ∈ W) (hxk : x k ≠ 0)
    (h0 : c * t k - a * x k = 0) : Ray E W (fun j => c * t j - a * x j) := by
  obtain ⟨m, hray, -, -⟩ := hx.pivot ht
  have hxp : ∀ j ∈ W, 0 ≤ x j := hx.nonneg
  have hxk' : 0 < x k := lt_of_le_of_ne (hxp k hk) hxk.symm
  -- both multiples are the least ratio
  have e : a = c * m := by
    have h1 := hray.nonneg k hk
    have h2 : c * (t k - m * x k) = (a - c * m) * x k := by linear_combination h0
    have h3 : 0 ≤ (a - c * m) * x k := h2 ▸ mul_nonneg hc.le h1
    have h4 : 0 ≤ a - c * m := nonneg_of_mul_nonneg_left h3 hxk'
    by_contra hne
    have h5 : 0 < a - c * m := lt_of_le_of_ne h4 fun h => hne (by linarith)
    -- then the multiple `m` is too small to reach a new zero
    have h6 : ∀ j ∈ W, t j - m * x j = 0 → x j = 0 := fun j hj h => by
      have h7 := hnn j hj
      have h8 : c * t j - a * x j = c * (t j - m * x j) - (a - c * m) * x j := by ring
      rw [h8, h, mul_zero, zero_sub] at h7
      by_contra hxj
      have := mul_pos h5 (lt_of_le_of_ne (hxp j hj) (Ne.symm hxj))
      linarith
    have h7 : zset W (fun j => t j - m * x j) ⊆ zset W x := fun j hj =>
      mem_zset.2 ⟨(mem_zset.1 hj).1, h6 j (mem_zset.1 hj).1 (mem_zset.1 hj).2⟩
    have h8 := hray.eq_of_subset hx h7
    -- but `t` does not vanish on the zero set
    obtain ⟨j, hj, hne⟩ := ht.ne
    have h9 : j ∈ zset W fun j => t j - m * x j := h8 ▸ hj
    refine hne ?_
    have h10 := (mem_zset.1 h9).2
    rw [(mem_zset.1 hj).2] at h10
    linarith
  refine hray.of_zero ⟨?_, hnn, ?_, ?_⟩
  · exact E.sub_mem (E.smul_mem c ht.mem) (E.smul_mem a hx.mem)
  · obtain ⟨j, hj, hne⟩ := hray.ne
    refine ⟨j, hj, ?_⟩
    rw [e, show c * t j - c * m * x j = c * (t j - m * x j) by ring]
    exact mul_ne_zero hc.ne' hne
  · ext j
    rw [mem_zset, mem_zset, e, show c * t j - c * m * x j = c * (t j - m * x j) by ring,
      mul_eq_zero, or_iff_right hc.ne']

omit [Fintype J] in
/-- The trace of a neighbor on the zero set. -/
theorem pivot_trace {x t : J → ℝ} {a c : ℝ} (hc : 0 < c) :
    zset W x ∩ zset W (fun j => c * t j - a * x j) = zset (zset W x) t := by
  ext j
  rw [mem_inter, mem_zset (W := zset W x)]
  refine and_congr_right fun hj => ?_
  rw [mem_zset, (mem_zset.1 hj).2, mul_zero, sub_zero, mul_eq_zero, or_iff_right hc.ne']
  exact and_iff_right (zset_subset _ _ hj)

/-- `complete_of_pivots`, where the marked zero sets need not belong to rays. -/
theorem complete_of_cands {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j)
    (hdim : 2 ≤ dim E W) (K H : Set (Finset J)) (hH : ∀ Z ∈ H, ∃ h, Cand E W Z h)
    (hpiv : ∀ v, Ray E W v → zset W v ∈ K → ∀ t, Ray E (zset W v) t →
      ∃ y, Ray E W y ∧ zset W y ≠ zset W v ∧ zset W v ∩ zset W y = zset (zset W v) t ∧
        (zset W y ∈ K ∨ zset W y ∈ H))
    (hvan : Vanishes (Gen H) (dim E W - 2)) {k : J → ℝ} (hk : Ray E W k)
    (hkK : zset W k ∈ K) (hkH : zset W k ∉ H) {u : J → ℝ} (hu : Ray E W u) :
    zset W u ∈ K ∨ zset W u ∈ H := by
  refine sep hx0 h0 hdim K H (fun Z hZ => ?_) (fun v w hv hw hK hne hd => ?_) hvan hk hkK hkH hu
  · obtain ⟨h, hh⟩ := hH Z hZ
    exact ⟨h, hh.mem, hh.nonneg, hh.ne, hh.zero⟩
  · have hn : Nbr E W v w := ⟨hne, hd⟩
    obtain ⟨y, hy, hyv, htr, hmem⟩ := hpiv v hv hK w (hv.tangent hw hn)
    rw [zset_trace (zset_subset W v)] at htr
    have e := hn.third hv hw hy (by rw [← htr]; exact inter_subset_right) hyv
    rw [e] at hmem
    exact hmem.imp_right fun h => ⟨_, h, inter_subset_right⟩

/-! ### Row permutations -/

/-- Move the rows of a vector. -/
def tw (γ : Equiv.Perm J) (y : J → ℝ) : J → ℝ := fun j => y (γ.symm j)

def img (γ : Equiv.Perm J) (Z : Finset J) : Finset J := Z.map γ.toEmbedding

omit [Fintype J] [DecidableEq J] in
theorem mem_img {γ : Equiv.Perm J} {Z : Finset J} {j : J} : j ∈ img γ Z ↔ γ.symm j ∈ Z := by
  simp only [img, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, e⟩ => by rw [← e]; simpa using hi, fun h => ⟨_, h, by simp⟩⟩

omit [Fintype J] [DecidableEq J] in
theorem img_mul (γ δ : Equiv.Perm J) (Z : Finset J) : img (γ * δ) Z = img γ (img δ Z) := by
  ext j; simp only [mem_img]; rfl

omit [Fintype J] [DecidableEq J] in
theorem img_one (Z : Finset J) : img 1 Z = Z := by ext j; simp only [mem_img]; rfl

omit [Fintype J] [DecidableEq J] in
theorem img_inv (γ : Equiv.Perm J) (Z : Finset J) : img γ⁻¹ (img γ Z) = Z := by
  rw [← img_mul, inv_mul_cancel, img_one]

omit [Fintype J] [DecidableEq J] in
theorem img_inj {γ : Equiv.Perm J} {A B : Finset J} (h : img γ A = img γ B) : A = B := by
  rw [← img_inv γ A, h, img_inv]

omit [Fintype J] in
theorem img_inter (γ : Equiv.Perm J) (A B : Finset J) : img γ (A ∩ B) = img γ A ∩ img γ B := by
  ext j; simp only [mem_img, mem_inter]

omit [Fintype J] [DecidableEq J] in
theorem zset_tw (γ : Equiv.Perm J) (W : Finset J) (y : J → ℝ) :
    zset (img γ W) (tw γ y) = img γ (zset W y) := by
  ext j; simp only [mem_zset, mem_img, tw]

/-- The permutations that preserve `E`. -/
def Pres (E : Submodule ℝ (J → ℝ)) : Submonoid (Equiv.Perm J) where
  carrier := {γ | ∀ y ∈ E, tw γ y ∈ E}
  one_mem' := fun _ hy => hy
  mul_mem' := fun {_ _} ha hb y hy => ha _ (hb y hy)

theorem Pres.inv {γ : Equiv.Perm J} (h : γ ∈ Pres E) : γ⁻¹ ∈ Pres E := by
  have h1 : γ⁻¹ = γ ^ (orderOf γ - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos γ), pow_orderOf_eq_one]
  rw [h1]; exact (Pres E).pow_mem h _

theorem Cand.tw {γ : Equiv.Perm J} (hγ : γ ∈ Pres E) {Z : Finset J} {y : J → ℝ}
    (h : Cand E W Z y) : Cand E (img γ W) (img γ Z) (Cone.tw γ y) := by
  refine ⟨hγ y h.mem, fun j hj => h.nonneg _ (mem_img.1 hj), ?_, by rw [zset_tw, h.zero]⟩
  obtain ⟨j, hj, hne⟩ := h.ne
  exact ⟨γ j, mem_img.2 (by simpa using hj), by simpa [Cone.tw] using hne⟩

theorem Ray.tw {γ : Equiv.Perm J} (hγ : γ ∈ Pres E) {y : J → ℝ} (h : Ray E W y) :
    Ray E (img γ W) (Cone.tw γ y) := by
  have h1 := h.cand.tw hγ
  refine ⟨h1.mem, h1.nonneg, h1.ne, fun w hw h0 => ?_⟩
  obtain ⟨a, ha⟩ := h.ray (Cone.tw γ⁻¹ w) (Pres.inv hγ w hw) fun j hj h2 =>
    h0 (γ j) (mem_img.2 (by simpa using hj)) (by simpa [Cone.tw] using h2)
  refine ⟨a, fun j hj => ?_⟩
  have := ha _ (mem_img.1 hj)
  have e : Cone.tw γ⁻¹ w (γ.symm j) = w j := by
    show w (γ⁻¹.symm (γ.symm j)) = w j
    rw [show γ⁻¹.symm (γ.symm j) = γ (γ.symm j) from rfl, Equiv.apply_symm_apply]
  rw [e] at this
  exact this

/-- The group generated by `S`, and equality up to this group. -/
def Sim (S : Set (Equiv.Perm J)) (A B : Finset J) : Prop :=
  ∃ γ ∈ Subgroup.closure S, B = img γ A

variable {S T : Set (Equiv.Perm J)}

omit [Fintype J] [DecidableEq J] in
theorem Sim.refl (A : Finset J) : Sim S A A := ⟨1, one_mem _, (img_one A).symm⟩

omit [Fintype J] [DecidableEq J] in
theorem Sim.symm {A B : Finset J} : Sim S A B → Sim S B A := by
  rintro ⟨γ, hγ, rfl⟩
  exact ⟨γ⁻¹, inv_mem hγ, (img_inv γ A).symm⟩

omit [Fintype J] [DecidableEq J] in
theorem Sim.trans {A B C : Finset J} : Sim S A B → Sim S B C → Sim S A C := by
  rintro ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, (img_mul δ γ A).symm⟩

omit [Fintype J] [DecidableEq J] in
theorem Sim.mono (h : S ⊆ T) {A B : Finset J} : Sim S A B → Sim T A B :=
  fun ⟨γ, hγ, e⟩ => ⟨γ, Subgroup.closure_mono h hγ, e⟩

omit [Fintype J] [DecidableEq J] in
theorem Sim.of_mem {γ : Equiv.Perm J} (h : γ ∈ S) (A : Finset J) : Sim S A (img γ A) :=
  ⟨γ, Subgroup.subset_closure h, rfl⟩

/-- Generators that preserve `E` and `W`. -/
structure Gens (E : Submodule ℝ (J → ℝ)) (W : Finset J) (S : Set (Equiv.Perm J)) : Prop where
  pres : S ⊆ Pres E
  fix : ∀ γ ∈ S, img γ W = W

theorem Gens.closure (h : Gens E W S) {γ : Equiv.Perm J} (hγ : γ ∈ Subgroup.closure S) :
    γ ∈ Pres E ∧ img γ W = W := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx => exact ⟨h.pres hx, h.fix x hx⟩
  | one => exact ⟨one_mem _, img_one W⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [img_mul, hy.2, hx.2]⟩
  | inv x _ hx => exact ⟨Pres.inv hx.1, by conv_lhs => rw [← hx.2, img_inv]⟩

theorem Gens.cand (h : Gens E W S) {A B : Finset J} (hs : Sim S A B) {y : J → ℝ}
    (hy : Cand E W A y) : ∃ y, Cand E W B y := by
  obtain ⟨γ, hγ, rfl⟩ := hs
  obtain ⟨h1, h2⟩ := h.closure hγ
  have := hy.tw h1
  rw [h2] at this
  exact ⟨_, this⟩

omit [Fintype J] [DecidableEq J] in
/-- A finite family closed under the generators is closed under the group. -/
theorem closed_of_gens [Finite J] {H : Set (Finset J)} (h : ∀ γ ∈ S, ∀ Z ∈ H, img γ Z ∈ H)
    {A B : Finset J} (hs : Sim S A B) (hA : A ∈ H) : B ∈ H := by
  obtain ⟨γ, hγ, rfl⟩ := hs
  suffices h1 : ∀ Z ∈ H, img γ Z ∈ H from h1 A hA
  induction hγ using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact fun Z hZ => by rwa [img_one]
  | mul x y _ _ hx hy => exact fun Z hZ => by rw [img_mul]; exact hx _ (hy _ hZ)
  | inv x _ hx =>
    have h2 : x⁻¹ = x ^ (orderOf x - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [h2]
    generalize orderOf x - 1 = n
    induction n with
    | zero => exact fun Z hZ => by rwa [pow_zero, img_one]
    | succ n ih => exact fun Z hZ => by rw [pow_succ', img_mul]; exact hx _ (ih _ hZ)

/-! ### The walk -/

/-- All neighbors of the ray with zero set `Z` are equal, up to the group, to members of `P`. -/
def Seen (E : Submodule ℝ (J → ℝ)) (W : Finset J) (S : Set (Equiv.Perm J)) (P : Set (Finset J))
    (Z : Finset J) : Prop :=
  ∀ t, Ray E Z t → ∃ y, Ray E W y ∧ zset W y ≠ Z ∧ Z ∩ zset W y = zset Z t ∧
    ∃ A ∈ P, Sim S A (zset W y)

omit [Fintype J] in
theorem Seen.mono {P Q : Set (Finset J)} {Z : Finset J} (h : Seen E W S P Z) (hPQ : P ⊆ Q) :
    Seen E W S Q Z := fun t ht => by
  obtain ⟨y, h1, h2, h3, A, hA, h4⟩ := h t ht
  exact ⟨y, h1, h2, h3, A, hPQ hA, h4⟩

/-- **The walk is complete.** `P` are the zero sets found, `D ⊆ P` those whose neighbors have been
found. The rest lies in `H`, which has no homology. -/
theorem walk_complete (hS : Gens E W S) {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j)
    (hdim : 2 ≤ dim E W) {P D H : Set (Finset J)} (hP : ∀ Z ∈ P, ∃ y, Cand E W Z y)
    (hDP : D ⊆ P) (hD : ∀ Z ∈ D, Seen E W S P Z) (hray : ∀ Z ∈ D, ∃ y, Ray E W y ∧ zset W y = Z)
    (hPH : ∀ Z ∈ P, Z ∈ D ∨ Z ∈ H) (hHP : ∀ Z ∈ H, ∃ A ∈ P, Sim S A Z)
    (hHS : ∀ γ ∈ S, ∀ Z ∈ H, img γ Z ∈ H) (hne : ∃ Z ∈ D, Z ∉ H)
    (hvan : Vanishes (Gen H) (dim E W - 2)) {u : J → ℝ} (hu : Ray E W u) :
    ∃ A ∈ P, Sim S A (zset W u) := by
  obtain ⟨Z0, hZ0, hZH⟩ := hne
  obtain ⟨k, hk, rfl⟩ := hray Z0 hZ0
  have key := complete_of_cands hx0 h0 hdim {Z | ∃ A ∈ D, Sim S A Z} H (fun Z hZ => ?_)
    (fun v hv hK t ht => ?_) hvan hk ⟨_, hZ0, Sim.refl _⟩ hZH hu
  · rcases key with ⟨A, hA, h⟩ | h
    · exact ⟨A, hDP hA, h⟩
    · exact hHP _ h
  · obtain ⟨A, hA, h⟩ := hHP Z hZ
    obtain ⟨y, hy⟩ := hP A hA
    exact hS.cand h hy
  · obtain ⟨A, hA, γ, hγ, e⟩ := hK
    obtain ⟨h1, h2⟩ := hS.closure hγ
    -- move `t` to the tangent cone of the representative
    have ht' : Ray E A (tw γ⁻¹ t) := by
      have := ht.tw (Pres.inv h1)
      rwa [e, img_inv] at this
    obtain ⟨y, a1, a2, a3, B, hB, a4⟩ := hD A hA _ ht'
    have hz : zset W (tw γ y) = img γ (zset W y) := by rw [← zset_tw, h2]
    have hB' : Sim S B (zset W (tw γ y)) := by
      rw [hz]; exact a4.trans ⟨γ, hγ, rfl⟩
    refine ⟨tw γ y, by have := a1.tw h1; rwa [h2] at this, ?_, ?_, ?_⟩
    · rw [hz, e]; exact fun h => a2 (img_inj h)
    · rw [hz, e, ← img_inter, a3, ← zset_tw]
      congr 1
      funext j
      show t (γ⁻¹.symm (γ.symm j)) = t j
      rw [show γ⁻¹.symm (γ.symm j) = γ (γ.symm j) from rfl, Equiv.apply_symm_apply]
    · rcases hPH B hB with h | h
      · exact Or.inl ⟨B, h, hB'⟩
      · exact Or.inr (closed_of_gens hHS hB' h)

end NineSites.Cone
