import NineSites.CensusSound

set_option autoImplicit false

/-! # Orbits, symmetries and the cuts joined to a point -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-! ### The symmetries of a point -/

/-- Relabelings with signs. -/
abbrev Grp := (Fin 9 → Bool) × Equiv.Perm (Fin 9)

/-- One instance for all statements below. -/
noncomputable instance (priority := high) fintypePerm : Fintype (Equiv.Perm (Fin 9)) :=
  Fintype.ofFinite _

theorem card_perm : Fintype.card (Equiv.Perm (Fin 9)) = 362880 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num [Nat.factorial]

theorem card_grp : Fintype.card Grp = 185794560 := by
  rw [Fintype.card_prod, card_perm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

theorem choices_sum (g : Fin 9 × Bool → ℕ) : (choices.map g).sum = ∑ a, g a := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp [choices, List.finRange_succ, Fin.sum_univ_succ]
  omega

theorem fits_back (x : Array Int) (v : Fin 9) (s : Bool) (k : ℕ) (F : ℕ → Fin 9 × Bool) : ∀ j : ℕ,
    fits x v s k j (back F j) = true ↔
      ∀ i < j, (F i).1 ≠ v ∧ cell x k i = flip (s != (F i).2) (cell x v (F i).1)
  | 0 => by simp [fits, back]
  | j + 1 => by
    rw [back, fits, Bool.and_eq_true, Bool.and_eq_true, fits_back x v s k F j]
    simp only [bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h
      exact ⟨h j (by omega), fun i hi => h i (by omega)⟩

theorem cell_mat (x : Array Int) (i j : Fin 9) : ((cell x i j : ℤ) : ℝ) = matOf 9 x i j :=
  (place_eq i j x).symm

theorem allowed_iff (x : Array Int) (f : Fin 9 → Fin 9 × Bool) :
    Allowed (fun l a => fits x a.1 a.2 l.length l.length l) 9 [] f ↔
      Function.Injective (fun i => (f i).1) ∧
        pull (fun i => (f i).2) (fun i => (f i).1) (matOf 9 x) = matOf 9 x := by
  let F : ℕ → Fin 9 × Bool := fun n => if h : n < 9 then f ⟨n, h⟩ else (0, false)
  have hF : ∀ i : Fin 9, F i = f i := fun i => by simp [F]
  have e : f = fun i : Fin 9 => F (0 + i) := by funext i; rw [zero_add, hF]
  have h1 := allowed_back (fun l a => fits x a.1 a.2 l.length l.length l) F 9 0
  rw [← e] at h1
  refine h1.trans ?_
  simp only [back_length, fits_back]
  have key : ∀ m i : Fin 9, cell x m i = flip ((f m).2 != (f i).2) (cell x (f m).1 (f i).1) ↔
      pull (fun i => (f i).2) (fun i => (f i).1) (matOf 9 x) m i = matOf 9 x m i := by
    intro m i
    have h2 : Mom.sg ((f m).2 != (f i).2) = Mom.sg (f m).2 * Mom.sg (f i).2 := by
      cases (f m).2 <;> cases (f i).2 <;> simp [Mom.sg]
    rw [← cell_mat x m i, pull, ← cell_mat, ← h2, ← cast_flip]
    exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h.symm⟩
  constructor
  · intro h
    have h2 : ∀ m i : Fin 9, i < m → (f i).1 ≠ (f m).1 ∧
        pull (fun i => (f i).2) (fun i => (f i).1) (matOf 9 x) m i = matOf 9 x m i := fun m i hi => by
      have h3 := h m (Nat.zero_le _) (by omega) i hi
      rw [hF, hF] at h3
      exact ⟨h3.1, (key m i).1 h3.2⟩
    refine ⟨fun i j hij => ?_, funext fun i => funext fun j => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact (h2 j i h3).1 hij
      · exact (h2 i j h3).1 hij.symm
    · rcases lt_trichotomy i j with h3 | rfl | h3
      · rw [((matOf_mat 9 x).pull _ _).symm, (matOf_mat 9 x).symm i j]; exact (h2 j i h3).2
      · rw [((matOf_mat 9 x).pull _ _).diag, (matOf_mat 9 x).diag]
      · exact (h2 i j h3).2
  · rintro ⟨h2, h3⟩ m - hm i hi
    have h4 : (⟨i, by omega⟩ : Fin 9) ≠ ⟨m, by omega⟩ := fun e => by
      have := congrArg Fin.val e; simp only at this; omega
    have h5 := hF ⟨i, by omega⟩
    have h6 := hF ⟨m, by omega⟩
    simp only at h5 h6
    rw [h5, h6]
    exact ⟨h2.ne h4, (key ⟨m, by omega⟩ ⟨i, by omega⟩).2 (congrFun (congrFun h3 _) _)⟩

open Classical in
theorem symmetries_spec (x : Array Int) :
    symmetries x = #{g : Grp | pull g.1 g.2 (matOf 9 x) = matOf 9 x} := by
  rw [symmetries, extensions_spec _ choices_sum, ← card_filter]
  symm
  refine card_bij (fun g _ i => (g.2 i, g.1 i)) ?_ ?_ ?_
  · intro g hg
    rw [mem_filter] at hg ⊢
    exact ⟨mem_univ _, (allowed_iff x _).2 ⟨g.2.injective, hg.2⟩⟩
  · intro g _ g' _ h
    have h1 : ∀ i, (g.2 i, g.1 i) = (g'.2 i, g'.1 i) := fun i => congrFun h i
    exact Prod.ext (funext fun i => (Prod.ext_iff.1 (h1 i)).2) (Equiv.ext fun i => (Prod.ext_iff.1 (h1 i)).1)
  · intro f hf
    rw [mem_filter] at hf
    obtain ⟨h1, h2⟩ := (allowed_iff x f).1 hf.2
    refine ⟨(fun i => (f i).2, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h1)), ?_, rfl⟩
    rw [mem_filter]
    exact ⟨mem_univ _, h2⟩

/-! ### The orbit of a point -/

/-- The zero set of the image of a point. -/
noncomputable def act (z : Array Int) (g : Grp) : Finset (RowT 9) :=
  zset univ (slack (z.getD 0 0 : ℝ) (pull g.1 g.2 (matOf 9 z)))

open Classical in
/-- The orbit of a point, as a finite set. -/
noncomputable def orbitF (z : Array Int) : Finset (Finset (RowT 9)) := univ.image (act z)

theorem mem_orbitF {z : Array Int} {Z : Finset (RowT 9)} : Z ∈ orbitF z ↔ Z ∈ Orbit z := by
  classical
  rw [orbitF, mem_image]
  constructor
  · rintro ⟨g, -, rfl⟩; exact ⟨g.1, g.2, g.2.bijective, rfl⟩
  · rintro ⟨σ, π, hπ, rfl⟩; exact ⟨(σ, Equiv.ofBijective π hπ), mem_univ _, rfl⟩

/-- First `h`, then `g`. -/
def comb (g h : Grp) : Grp := (fun i => xor (g.1 i) (h.1 (g.2 i)), g.2.trans h.2)

theorem comb_bij (g : Grp) : Function.Bijective (comb g) := by
  refine Finite.injective_iff_bijective.1 fun h h' e => ?_
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  refine Prod.ext (funext fun i => ?_) (Equiv.ext fun i => ?_)
  · have := congrFun e1 (g.2.symm i)
    simpa [comb] using this
  · have := congrArg (fun p : Equiv.Perm (Fin 9) => p (g.2.symm i)) e2
    simpa [comb] using this

theorem pull_comb (g h : Grp) (r : Fin 9 → Fin 9 → ℝ) :
    pull (comb g h).1 (comb g h).2 r = pull g.1 g.2 (pull h.1 h.2 r) := by
  rw [pull_pull]; rfl

theorem pull_inj (g : Grp) {r s : Fin 9 → Fin 9 → ℝ} (h : pull g.1 g.2 r = pull g.1 g.2 s) : r = s := by
  funext i j
  have h1 := congrFun (congrFun h (g.2.symm i)) (g.2.symm j)
  simp only [pull, Equiv.apply_symm_apply] at h1
  have h2 : ∀ b : Bool, Mom.sg b ≠ 0 := fun b => by cases b <;> simp [Mom.sg]
  exact mul_left_cancel₀ (mul_ne_zero (h2 _) (h2 _)) h1

variable {z : Array Int}

theorem act_ray (hz : Cone.Ray (En 9) univ (vecOf 9 z)) (g : Grp) :
    Cone.Ray (En 9) univ (slack (z.getD 0 0 : ℝ) (pull g.1 g.2 (matOf 9 z))) :=
  ray_pull (matOf_mat 9 z) hz g.1 g.2.bijective

theorem act_eq_iff (hz : Cone.Ray (En 9) univ (vecOf 9 z)) {g h : Grp} :
    act z g = act z h ↔ pull g.1 g.2 (matOf 9 z) = pull h.1 h.2 (matOf 9 z) := by
  constructor
  · intro e
    obtain ⟨c, -, h1, h2⟩ := ray_eq ((matOf_mat 9 z).pull h.1 h.2) ((matOf_mat 9 z).pull g.1 g.2)
      (act_ray hz h) (act_ray hz g) e
    have h3 := ((ray_iff (by norm_num) (matOf_mat 9 z)).1 hz).1
    have h4 : c = 1 := mul_right_cancel₀ h3.ne' (by rw [← h1, one_mul])
    funext i j
    rw [h2, h4, one_mul]
  · intro e; unfold act; rw [e]

open Classical in
theorem card_filter_comp {e : Grp → Grp} (he : Function.Bijective e) (p : Grp → Prop) :
    #{g | p (e g)} = #{g | p g} := by
  rw [card_filter, card_filter]
  exact he.sum_comp fun g => if p g then 1 else 0

open Classical in
theorem card_fiber (hz : Cone.Ray (En 9) univ (vecOf 9 z)) (g : Grp) :
    #{h | act z h = act z g} = symmetries z := by
  rw [symmetries_spec, ← card_filter_comp (comb_bij g)]
  congr 1
  ext h
  rw [mem_filter, mem_filter, act_eq_iff hz, pull_comb]
  exact and_congr_right fun _ => ⟨fun e => pull_inj g e, fun e => by rw [e]⟩

open Classical in
/-- Orbit and stabilizer. -/
theorem card_act (hz : Cone.Ray (En 9) univ (vecOf 9 z)) (p : Finset (RowT 9) → Prop) :
    #{g | p (act z g)} = #{Z ∈ orbitF z | p Z} * symmetries z := by
  have h1 : ∀ g ∈ (univ.filter fun g => p (act z g)), act z g ∈ (orbitF z).filter p := fun g hg =>
    mem_filter.2 ⟨mem_image_of_mem _ (mem_univ g), (mem_filter.1 hg).2⟩
  rw [card_eq_sum_card_fiberwise h1, sum_const_nat]
  intro Z hZ
  obtain ⟨h2, h3⟩ := mem_filter.1 hZ
  obtain ⟨g, -, rfl⟩ := mem_image.1 h2
  rw [← card_fiber hz g, filter_filter]
  congr 1
  ext h
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun e => ⟨by rw [e]; exact h3, e⟩⟩

theorem orbit_size (hz : Cone.Ray (En 9) univ (vecOf 9 z)) :
    #(orbitF z) * symmetries z = 185794560 := by
  classical
  have h := card_act hz fun _ => True
  rw [filter_true, filter_true, card_univ, card_grp] at h
  exact h.symm

/-! ### Points joined to the cut with all signs equal -/

/-- The zero set of the cut with all signs equal. -/
noncomputable def base0 : Finset (RowT 9) := zset univ (slack 1 oneM)

/-- The zero set `Z` belongs to a neighbor of this cut. -/
def Joined (Z : Finset (RowT 9)) : Prop :=
  Z ≠ base0 ∧ Cone.dim (face (En 9) (base0 ∩ Z)) univ = 2

theorem joined_iff (y : RowT 9 → ℝ) :
    Joined (zset univ y) ↔ Nbr (En 9) univ (slack 1 oneM) y := Iff.rfl

theorem cutM_pull (σ : Fin 9 → Bool) (π : Equiv.Perm (Fin 9)) :
    pull σ π (cutM (σ ∘ π.symm)) = oneM := by
  funext i j
  simp only [pull, cutM, Function.comp, Equiv.symm_apply_apply, oneM]
  have h1 := sg_mul_self (σ i)
  have h2 := sg_mul_self (σ j)
  linear_combination (Mom.sg (σ j) * Mom.sg (σ j)) * h1 + h2

theorem joined_act (g : Grp) : Joined (act z g) ↔
    Nbr (En 9) univ (vecOf 9 z) (slack 1 (cutM (g.1 ∘ g.2.symm))) := by
  obtain ⟨γ, hγ, h⟩ := relabel g.1 g.2.bijective
  have hm : Mat 1 (cutM (g.1 ∘ g.2.symm)) :=
    ⟨fun i j => mul_comm _ _, fun i => sg_mul_self _⟩
  have e1 := h _ _ hm
  have e2 := h _ _ (matOf_mat 9 z)
  rw [show pull g.1 g.2 (cutM (g.1 ∘ g.2.symm)) = oneM from cutM_pull g.1 g.2] at e1
  rw [act, joined_iff, ← e1, ← e2]
  constructor
  · intro hn
    have := hn.tw (Pres.inv hγ)
    rw [inv_tw, inv_tw] at this
    exact this.symm
  · intro hn; exact hn.symm.tw hγ

theorem cutOf_cons (f : Fin 8 → Bool) :
    vecOf 9 (cutOf (List.ofFn f)) = slack 1 (cutM (Fin.cons false f : Fin 9 → Bool)) := by
  rw [cutOf_vec]
  congr 1
  have key : ∀ i, (cutSigned (List.ofFn f)).sgn i = (Fin.cons false f : Fin 9 → Bool) i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Signed.sgn, Signed.sign, cutSigned]
    · have hk : k.val < (List.ofFn f).length := by simp
      show ((false :: List.ofFn f).toArray).getD (k.val + 1) false = _
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hk, List.getElem_ofFn]; rfl
  funext i j
  simp only [pull, key, oneM, cutM, mul_one]

theorem cutM_not (f : Fin 8 → Bool) : cutM (Fin.cons true f : Fin 9 → Bool) =
    cutM (Fin.cons false (fun i => !f i) : Fin 9 → Bool) := by
  have h : ∀ i : Fin 9, Mom.sg ((Fin.cons true f : Fin 9 → Bool) i) =
      -Mom.sg ((Fin.cons false (fun i => !f i) : Fin 9 → Bool) i) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Mom.sg]
    · simp only [Fin.cons_succ]; rw [Met.sg_not, neg_neg]
  funext i j
  simp only [cutM, h]; ring

open Classical in
theorem card_joined_act (hz : Cone.Ray (En 9) univ (vecOf 9 z)) {n : ℕ} (hn : degree z = some n) :
    #{g | Joined (act z g)} = 725760 * n := by
  let P : (Fin 9 → Bool) → ℕ := fun τ =>
    if Nbr (En 9) univ (vecOf 9 z) (slack 1 (cutM τ)) then 1 else 0
  have h1 : ∑ τ, P τ = 2 * n := by
    have h2 : ∀ f : Fin 8 → Bool, P (Fin.cons true f) = P (Fin.cons false fun i => !f i) := fun f => by
      simp only [P]; rw [cutM_not]
    have h3 : ∑ f : Fin 8 → Bool, P (Fin.cons false fun i => !f i) =
        ∑ f : Fin 8 → Bool, P (Fin.cons false f) :=
      (Equiv.arrowCongr (Equiv.refl (Fin 8)) (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)).sum_comp fun f => P (Fin.cons false f)
    have h4 : n = ∑ f : Fin 8 → Bool, P (Fin.cons false f) := by
      rw [degree_spec hz hn, card_filter]
      refine sum_congr rfl fun f _ => ?_
      simp only [P]; rw [cutOf_cons]
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    show ∑ f : Fin 8 → Bool, P (Fin.cons true f) + ∑ f : Fin 8 → Bool, P (Fin.cons false f) = _
    rw [sum_congr rfl fun f _ => h2 f, h3, ← h4]; omega
  have h5 : #{g | Joined (act z g)} = ∑ g : Grp, P (g.1 ∘ g.2.symm) := by
    rw [card_filter]
    exact sum_congr rfl fun g _ => by simp only [P, joined_act]
  rw [h5, Fintype.sum_prod_type_right]
  have h6 : ∀ π : Equiv.Perm (Fin 9), ∑ σ : Fin 9 → Bool, P (σ ∘ π.symm) = 2 * n := fun π => by
    rw [← h1]
    exact (Equiv.arrowCongr π (Equiv.refl Bool)).sum_comp P
  rw [sum_congr rfl fun π _ => h6 π, sum_const, card_univ, card_perm, smul_eq_mul]
  ring

open Classical in
/-- **One point.** The two numbers computed by `row`. -/
theorem row_spec (hz : Cone.Ray (En 9) univ (vecOf 9 z)) {u v : ℕ} (h : row z = some (u, v)) :
    #(orbitF z) = u ∧ #{Z ∈ orbitF z | Joined Z} = v := by
  unfold row at h
  split at h
  · exact absurd h (by simp)
  · rename_i n hn
    have h := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have h1 := orbit_size hz
    have h2 : 0 < symmetries z := Nat.pos_of_ne_zero fun e => by rw [e] at h1; omega
    refine ⟨(Nat.div_eq_of_eq_mul_left h2 h1.symm).symm, ?_⟩
    have h3 := card_joined_act hz hn
    rw [card_act hz] at h3
    exact (Nat.div_eq_of_eq_mul_left h2 h3.symm).symm

end NineSites.Topo
