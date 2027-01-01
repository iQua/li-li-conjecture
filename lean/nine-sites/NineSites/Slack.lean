import NineSites.Separation
import NineSites.Homology

set_option autoImplicit false

/-!
# Slack cones

A cone is given by a space `E` of real functions on the rows and a set `W` of active rows: its
elements are the members of `E` that are nonnegative on `W`, and only their values on `W` count.
A tangent cone keeps `E` and has fewer active rows. A face replaces `E` by the subspace vanishing
on some rows. `sep` is the separation theorem in this form.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Restriction to the active rows. -/
def res (W : Finset J) : (J → ℝ) →ₗ[ℝ] (W → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val

omit [Fintype J] [DecidableEq J] in
@[simp] theorem res_apply (W : Finset J) (x : J → ℝ) (j : W) : res W x j = x j.val := rfl

noncomputable def dim (E : Submodule ℝ (J → ℝ)) (W : Finset J) : ℕ := finrank ℝ (E.map (res W))

def face (E : Submodule ℝ (J → ℝ)) (σ : Finset J) : Submodule ℝ (J → ℝ) where
  carrier := {x | x ∈ E ∧ ∀ j ∈ σ, x j = 0}
  add_mem' := fun ha hb => ⟨E.add_mem ha.1 hb.1, fun j hj => by simp [ha.2 j hj, hb.2 j hj]⟩
  zero_mem' := ⟨E.zero_mem, fun j _ => rfl⟩
  smul_mem' := fun c x hx => ⟨E.smul_mem c hx.1, fun j hj => by simp [hx.2 j hj]⟩

omit [Fintype J] [DecidableEq J] in
theorem mem_face {E : Submodule ℝ (J → ℝ)} {σ : Finset J} {x : J → ℝ} :
    x ∈ face E σ ↔ x ∈ E ∧ ∀ j ∈ σ, x j = 0 := Iff.rfl

open Classical in
noncomputable def zset (W : Finset J) (x : J → ℝ) : Finset J := W.filter fun j => x j = 0

omit [Fintype J] [DecidableEq J] in
theorem mem_zset {W : Finset J} {x : J → ℝ} {j : J} : j ∈ zset W x ↔ j ∈ W ∧ x j = 0 := by
  simp [zset]

omit [Fintype J] [DecidableEq J] in
theorem zset_subset (W : Finset J) (x : J → ℝ) : zset W x ⊆ W := fun _ h => (mem_zset.1 h).1

structure Ray (E : Submodule ℝ (J → ℝ)) (W : Finset J) (x : J → ℝ) : Prop where
  mem : x ∈ E
  nonneg : ∀ j ∈ W, 0 ≤ x j
  ne : ∃ j ∈ W, x j ≠ 0
  ray : ∀ y ∈ E, (∀ j ∈ W, x j = 0 → y j = 0) → ∃ a : ℝ, ∀ j ∈ W, y j = a * x j

omit [Fintype J] [DecidableEq J] in
theorem zset_of_mul {W : Finset J} {x y : J → ℝ} (hy : ∃ j ∈ W, y j ≠ 0) {a : ℝ}
    (h : ∀ j ∈ W, y j = a * x j) : zset W y = zset W x := by
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj, hne⟩ := hy
    exact hne (by rw [h j hj, zero_mul])
  ext j
  rw [mem_zset, mem_zset]
  exact and_congr_right fun hj => by rw [h j hj, mul_eq_zero, or_iff_right ha]

omit [Fintype J] [DecidableEq J] in
theorem Ray.eq_of_subset {E : Submodule ℝ (J → ℝ)} {W : Finset J} {x y : J → ℝ} (hx : Ray E W x)
    (hy : Ray E W y) (h : zset W x ⊆ zset W y) : zset W y = zset W x := by
  obtain ⟨a, ha⟩ := hx.ray y hy.mem fun j hj h0 => (mem_zset.1 (h (mem_zset.2 ⟨hj, h0⟩))).2
  exact zset_of_mul hy.ne ha

/-! ### Transfer of chains to the active rows -/

/-- A set of active rows as a set of rows. -/
def up {W : Finset J} (τ : Finset W) : Finset J := τ.map (Function.Embedding.subtype _)

omit [Fintype J] [DecidableEq J] in
theorem mem_up {W : Finset J} {τ : Finset W} {j : J} : j ∈ up τ ↔ ∃ h : j ∈ W, (⟨j, h⟩ : W) ∈ τ := by
  simp [up]

omit [Fintype J] [DecidableEq J] in
theorem up_subset {W : Finset J} (τ : Finset W) : up τ ⊆ W := fun _ h => (mem_up.1 h).1

omit [Fintype J] [DecidableEq J] in
theorem up_le {W : Finset J} {σ τ : Finset W} : up σ ⊆ up τ ↔ σ ⊆ τ := by simp [up]

omit [Fintype J] [DecidableEq J] in
theorem card_up {W : Finset J} (τ : Finset W) : (up τ).card = τ.card := card_map _

omit [Fintype J] in
theorem up_insert {W : Finset J} (j : W) (τ : Finset W) : up (insert j τ) = insert j.val (up τ) := by
  simp [up, map_insert]

/-- A set of rows as a set of active rows. -/
def down (W : Finset J) (τ : Finset J) : Finset W := univ.filter fun j => j.val ∈ τ

omit [Fintype J] in
theorem mem_down {W : Finset J} {τ : Finset J} {j : W} : j ∈ down W τ ↔ j.val ∈ τ := by simp [down]

omit [Fintype J] in
theorem down_up {W : Finset J} (τ : Finset W) : down W (up τ) = τ := by
  ext j; rw [mem_down, mem_up]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩

omit [Fintype J] in
theorem up_down {W τ : Finset J} (h : τ ⊆ W) : up (down W τ) = τ := by
  ext j; rw [mem_up]; exact ⟨fun ⟨_, h'⟩ => mem_down.1 h', fun h' => ⟨h h', mem_down.2 h'⟩⟩

theorem sum_compl_up {W : Finset J} (τ : Finset W) (f : J → ZMod 2) (hf : ∀ j ∉ W, f j = 0) :
    ∑ j ∈ (up τ)ᶜ, f j = ∑ j ∈ τᶜ, f j.val := by
  have h1 : ∑ j ∈ τᶜ, f j.val = ∑ j ∈ up τᶜ, f j := by rw [up, sum_map]; rfl
  rw [h1]
  refine (sum_subset (fun j hj => ?_) fun j hj hn => hf j fun hW => hn ?_).symm
  · obtain ⟨hW, h⟩ := mem_up.1 hj
    exact mem_compl.2 fun h' => (mem_compl.1 h) (mem_up.1 h').2
  · exact mem_up.2 ⟨hW, mem_compl.2 fun h => (mem_compl.1 hj) (mem_up.2 ⟨hW, h⟩)⟩

theorem vanishes_down {W : Finset J} {H : Set (Finset J)} (hH : ∀ Z ∈ H, Z ⊆ W) {k : ℕ}
    (h : Vanishes (Gen H) k) : Vanishes {τ : Finset W | ∃ Z ∈ {Z | up Z ∈ H}, τ ⊆ Z} k := by
  intro z hz hbd
  let z' : Chain J := fun τ => if τ ⊆ W then z (down W τ) else 0
  have hz' : On (Gen H) k z' := by
    intro τ hτ
    by_cases hW : τ ⊆ W
    · have h1 : z (down W τ) ≠ 0 := by simpa [z', hW] using hτ
      obtain ⟨hc, Z, hZ, hs⟩ := hz _ h1
      refine ⟨by rw [← hc, ← card_up, up_down hW], up Z, hZ, ?_⟩
      rw [← up_down hW]; exact up_le.2 hs
    · exact absurd (by simp [z', hW]) hτ
  have hbd' : bd z' = 0 := by
    funext τ
    by_cases hW : τ ⊆ W
    · have h1 := congrFun hbd (down W τ)
      rw [← up_down hW, bd, sum_compl_up _ _ fun j hj => ?_]
      · refine Eq.trans ?_ h1
        rw [bd]
        refine sum_congr rfl fun j _ => ?_
        have hs : insert j.val (up (down W τ)) ⊆ W := insert_subset j.2 (up_subset _)
        simp only [z', ite_eq_left hs]
        rw [← up_insert, down_up]
      · exact ite_eq_right fun hs => hj (hs (mem_insert_self _ _))
    · exact sum_eq_zero fun j _ => ite_eq_right fun hs => hW ((subset_insert _ _).trans hs)
  obtain ⟨w, hw, hbw⟩ := h z' hz' hbd'
  refine ⟨fun τ => w (up τ), fun τ hτ => ?_, ?_⟩
  · obtain ⟨hc, Z, hZ, hs⟩ := hw _ hτ
    refine ⟨by rw [← hc, card_up], down W Z, ?_, ?_⟩
    · rw [Set.mem_setOf_eq, up_down (hH Z hZ)]; exact hZ
    · rw [← up_le, up_down (hH Z hZ)]; exact hs
  · funext τ
    have h1 := congrFun hbw (up τ)
    rw [bd, sum_compl_up _ _ fun j hj => ?_] at h1
    · simp only [z', ite_eq_left (up_subset τ), down_up] at h1
      rw [← h1, bd]
      exact sum_congr rfl fun j _ => by rw [up_insert]
    · by_contra hne
      obtain ⟨_, Z, hZ, hs⟩ := hw _ hne
      exact hj (hH Z hZ (hs (mem_insert_self _ _)))

/-! ### Planes -/

omit [Fintype J] [DecidableEq J] in
theorem pair_independent {W : Finset J} {x y : J → ℝ} (hx : ∃ j ∈ W, x j ≠ 0)
    (hxy : ∀ a : ℝ, ¬ ∀ j ∈ W, y j = a * x j) : LinearIndependent ℝ ![res W x, res W y] := by
  refine (LinearIndependent.pair_iff' ?_).2 fun a h => hxy a fun j hj => ?_
  · intro h
    obtain ⟨j, hj, hne⟩ := hx
    exact hne (congrFun h ⟨j, hj⟩)
  · exact (congrFun h ⟨j, hj⟩).symm

omit [Fintype J] [DecidableEq J] in
theorem dim_two_iff {E : Submodule ℝ (J → ℝ)} {W : Finset J} {x y : J → ℝ} (hx : x ∈ E)
    (hy : y ∈ E) (hx0 : ∃ j ∈ W, x j ≠ 0) (hxy : ∀ a : ℝ, ¬ ∀ j ∈ W, y j = a * x j) :
    dim E W = 2 ↔ ∀ w ∈ E, ∃ a b : ℝ, ∀ j ∈ W, w j = a * x j + b * y j := by
  have hli := pair_independent hx0 hxy
  have h2 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h2
  have hle : Submodule.span ℝ (Set.range ![res W x, res W y]) ≤ E.map (res W) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.mem_map_of_mem hx
    · exact Submodule.mem_map_of_mem hy
  have hr : Set.range ![res W x, res W y] = {res W x, res W y} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  constructor
  · intro h w hw
    have h3 := Submodule.eq_of_le_of_finrank_eq hle (by rw [h2]; exact h.symm)
    have h4 : res W w ∈ Submodule.span ℝ (Set.range ![res W x, res W y]) :=
      h3 ▸ Submodule.mem_map_of_mem hw
    rw [hr, Submodule.mem_span_pair] at h4
    obtain ⟨a, b, h⟩ := h4
    exact ⟨a, b, fun j hj => (congrFun h ⟨j, hj⟩).symm⟩
  · intro h
    have h3 : E.map (res W) ≤ Submodule.span ℝ (Set.range ![res W x, res W y]) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, b, hab⟩ := h w hw
      rw [hr, Submodule.mem_span_pair]
      exact ⟨a, b, funext fun j => (hab j.val j.2).symm⟩
    rw [dim, le_antisymm h3 hle, h2]

/-! ### The separation theorem -/

section Bridge
variable (E : Submodule ℝ (J → ℝ)) (W : Finset J)

/-- The rows as functionals on the values. -/
def row (j : W) : Dual ℝ (E.map (res W)) := (LinearMap.proj j).comp (E.map (res W)).subtype

noncomputable def ev {x : J → ℝ} (hx : x ∈ E) : Dual ℝ (Dual ℝ (E.map (res W))) :=
  Dual.eval ℝ _ ⟨res W x, Submodule.mem_map_of_mem hx⟩

variable {E W}

omit [Fintype J] [DecidableEq J] in
theorem ev_row {x : J → ℝ} (hx : x ∈ E) (j : W) : ev E W hx (row E W j) = x j.val := rfl

omit [Fintype J] [DecidableEq J] in
theorem exists_ev (φ : Dual ℝ (Dual ℝ (E.map (res W)))) : ∃ x, ∃ hx : x ∈ E, φ = ev E W hx := by
  obtain ⟨⟨_, x, hx, rfl⟩, h⟩ := (evalEquiv ℝ (E.map (res W))).surjective φ
  exact ⟨x, hx, h.symm⟩

omit [Fintype J] [DecidableEq J] in
theorem ev_ext {φ ψ : Dual ℝ (Dual ℝ (E.map (res W)))} (h : ∀ j, φ (row E W j) = ψ (row E W j)) :
    φ = ψ := by
  obtain ⟨x, hx, rfl⟩ := exists_ev φ
  obtain ⟨y, hy, rfl⟩ := exists_ev ψ
  have : res W x = res W y := funext h
  simp only [ev, this]

omit [Fintype J] [DecidableEq J] in
theorem span_row : Submodule.span ℝ (Set.range (row E W)) = ⊤ := by
  by_contra h
  obtain ⟨φ, hne, h0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h)
    inferInstance
  refine hne (ev_ext fun j => ?_)
  have h1 : φ (row E W j) ∈ (Submodule.span ℝ (Set.range (row E W))).map φ :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
  rw [h0, Submodule.mem_bot] at h1
  simpa using h1

omit [Fintype J] in
theorem up_zs {x : J → ℝ} (hx : x ∈ E) : up (zs (row E W) (ev E W hx)) = zset W x := by
  ext j
  rw [mem_up, mem_zset]
  constructor
  · rintro ⟨hj, h⟩
    exact ⟨hj, (mem_zs _).1 h⟩
  · rintro ⟨hj, h⟩
    exact ⟨hj, (mem_zs _).2 h⟩

omit [Fintype J] [DecidableEq J] in
theorem isRay_iff {x : J → ℝ} (hx : x ∈ E) : IsRay (row E W) (ev E W hx) ↔ Ray E W x := by
  constructor
  · intro h
    refine ⟨hx, fun j hj => h.nonneg ⟨j, hj⟩, ?_, fun y hy h0 => ?_⟩
    · by_contra hn
      push Not at hn
      exact h.ne (ev_ext fun j => (hn j.val j.2).trans (LinearMap.zero_apply _).symm)
    · obtain ⟨a, ha⟩ := h.ray (ev E W hy) fun j hj => h0 j.val j.2 hj
      exact ⟨a, fun j hj => LinearMap.congr_fun ha (row E W ⟨j, hj⟩)⟩
  · intro h
    refine ⟨fun h0 => ?_, fun j => h.nonneg j.val j.2, fun φ hφ => ?_⟩
    · obtain ⟨j, hj, hne⟩ := h.ne
      exact hne (LinearMap.congr_fun h0 (row E W ⟨j, hj⟩))
    · obtain ⟨y, hy, rfl⟩ := exists_ev φ
      obtain ⟨a, ha⟩ := h.ray y hy fun j hj h0 => hφ ⟨j, hj⟩ h0
      exact ⟨a, ev_ext fun j => ha j.val j.2⟩

end Bridge

/-- **Separation by marks, for slack cones.** -/
theorem sep {E : Submodule ℝ (J → ℝ)} {W : Finset J} {x0 : J → ℝ} (hx0 : x0 ∈ E)
    (h0 : ∀ j ∈ W, 0 < x0 j) (hdim : 2 ≤ dim E W) (K H : Set (Finset J))
    (hH : ∀ Z ∈ H, ∃ h ∈ E, (∀ j ∈ W, 0 ≤ h j) ∧ (∃ j ∈ W, h j ≠ 0) ∧ zset W h = Z)
    (hclosed : ∀ v u, Ray E W v → Ray E W u → zset W v ∈ K → zset W u ≠ zset W v →
      dim (face E (zset W v ∩ zset W u)) W = 2 →
      zset W u ∈ K ∨ ∃ Z ∈ H, zset W v ∩ zset W u ⊆ Z)
    (hvan : Vanishes (Gen H) (dim E W - 2)) {k : J → ℝ} (hk : Ray E W k)
    (hkK : zset W k ∈ K) (hkH : zset W k ∉ H) {u : J → ℝ} (hu : Ray E W u) :
    zset W u ∈ K ∨ zset W u ∈ H := by
  have hfin : finrank ℝ (Dual ℝ (E.map (res W))) = dim E W := Subspace.dual_finrank_eq
  have hHW : ∀ Z ∈ H, Z ⊆ W := fun Z hZ => by
    obtain ⟨h, _, _, _, rfl⟩ := hH Z hZ
    exact zset_subset W h
  have key := separation_marks (R := row E W) span_row (x0 := ev E W hx0)
    (fun j => h0 j.val j.2) (by rw [hfin]; exact hdim) {Z | up Z ∈ K} {Z | up Z ∈ H} ?_ ?_
    (by rw [hfin]; exact vanishes_down hHW hvan)
    ((isRay_iff hk.mem).2 hk) (by rw [Set.mem_setOf_eq, up_zs]; exact hkK)
    (by rw [Set.mem_setOf_eq, up_zs]; exact hkH) ((isRay_iff hu.mem).2 hu)
  · simpa only [Set.mem_setOf_eq, up_zs] using key
  · intro Z hZ
    obtain ⟨h, hE, hnn, ⟨j, hj, hne⟩, e⟩ := hH _ hZ
    refine ⟨ev E W hE, fun h0 => hne (LinearMap.congr_fun h0 (row E W ⟨j, hj⟩)),
      fun j => hnn j.val j.2, ?_⟩
    have h1 : up (zs (row E W) (ev E W hE)) = up Z := by rw [up_zs, e]
    rw [← down_up (zs (row E W) (ev E W hE)), h1, down_up]
  · intro φ ψ hφ hψ hK hadj
    obtain ⟨v, hv, rfl⟩ := exists_ev φ
    obtain ⟨w, hw, rfl⟩ := exists_ev ψ
    obtain ⟨hne, τ, hτv, hτw, hL, hc⟩ := hadj
    have hv' := (isRay_iff hv).1 hφ
    have hw' := (isRay_iff hw).1 hψ
    have hne' : zset W w ≠ zset W v := fun e => hne (by
      rw [← down_up (zs (row E W) (ev E W hw)), up_zs, e, ← up_zs hv, down_up])
    have hd : dim (face E (zset W v ∩ zset W w)) W = 2 := by
      refine (dim_two_iff (x := v) (y := w) (mem_face.2 ⟨hv, fun j hj => (mem_zset.1 (mem_inter.1 hj).1).2⟩)
        (mem_face.2 ⟨hw, fun j hj => (mem_zset.1 (mem_inter.1 hj).2).2⟩) hv'.ne
        fun a ha => hne' (zset_of_mul hw'.ne ha)).2 fun y hy => ?_
      have hτ : ∀ j ∈ τ, ev E W hy.1 (row E W j) = 0 := fun j hj => hy.2 j.val (mem_inter.2
        ⟨mem_zset.2 ⟨j.2, (mem_zs _).1 (hτv hj)⟩, mem_zset.2 ⟨j.2, (mem_zs _).1 (hτw hj)⟩⟩)
      obtain ⟨a, b, h⟩ := ann_plane hφ.ne hτv hL hc (fun j hj => (mem_zs _).1 (hτw hj))
        (fun a ha => hne' (zset_of_mul hw'.ne fun j hj =>
          LinearMap.congr_fun ha (row E W ⟨j, hj⟩))) hτ
      refine ⟨b, a, fun j hj => ?_⟩
      have h1 := LinearMap.congr_fun h (row E W ⟨j, hj⟩)
      have h2 : y j = a * w j + b * v j := h1
      rw [h2, add_comm]
    rcases hclosed v w hv' hw' (by rwa [Set.mem_setOf_eq, up_zs] at hK) hne' hd with h | ⟨Z, hZ, hs⟩
    · left; rw [Set.mem_setOf_eq, up_zs]; exact h
    · refine Or.inr ⟨down W Z, by rw [Set.mem_setOf_eq, up_down (hHW Z hZ)]; exact hZ, ?_⟩
      intro j hj
      obtain ⟨h1, h2⟩ := mem_inter.1 hj
      exact mem_down.2 (hs (mem_inter.2 ⟨mem_zset.2 ⟨j.2, (mem_zs _).1 h1⟩,
        mem_zset.2 ⟨j.2, (mem_zs _).1 h2⟩⟩))

end NineSites.Cone
