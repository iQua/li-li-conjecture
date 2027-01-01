import NineSites.Link
import NineSites.FiveSound

set_option autoImplicit false

/-!
# The rays other than cuts form a connected graph

`conn_cuts` is the statement for nine sites. A ray that is not a cut violates an inequality
valid for cuts, by the local obstruction already on fewer sites. The threshold argument links it
to a ray with more repeated sites. The induction ends with five sites, where the enumeration
leaves the switchings of the constant vector `2/3`. These are linked by common pentagonal
inequalities.
-/
namespace NineSites.Met
open Finset NineSites.Mom

section Third
variable {V : Type} [DecidableEq V]

theorem third_mat : Mat 3 (third : V → V → ℝ) :=
  ⟨fun i j => by simp only [third, eq_comm], fun i => by simp [third]⟩

theorem third_nn : Nn 3 (third : V → V → ℝ) := by
  intro i j k a b c
  unfold rho third
  by_cases h1 : i = j <;> by_cases h2 : i = k <;> by_cases h3 : j = k <;>
    simp only [h1, h2, h3, if_true, if_false] <;>
    cases a <;> cases b <;> cases c <;>
    simp_all [sg] <;> norm_num

variable [Fintype V]

theorem exists_off (h5 : 5 ≤ Fintype.card V) (S : Finset V) (hS : S.card ≤ 4) : ∃ x, x ∉ S := by
  by_contra h
  push Not at h
  have : (univ : Finset V) ⊆ S := fun x _ => h x
  have := card_le_card this
  rw [card_univ] at this
  omega

/-- The constant vector is determined by its tight perimeters. -/
theorem third_full (h5 : 5 ≤ Fintype.card V) : Full 3 (third : V → V → ℝ) := by
  intro h s hs hd hz
  have tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → s + h i j + h i k + h j k = 0 := by
    intro i j k h1 h2 h3
    have := hz i j k false false false (by simp [rho, third, h1, h2, h3, sg]; norm_num)
    simpa [rho, sg] using this
  -- two sites have the same value at a third one
  have same : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → h i k = h j k := by
    intro i j k hij hik hjk
    obtain ⟨l, hl⟩ := exists_off h5 {i, j, k} (card_le_three.trans (by norm_num))
    obtain ⟨m, hm⟩ := exists_off h5 {i, j, k, l} card_le_four
    simp only [mem_insert, mem_singleton, not_or] at hl hm
    obtain ⟨l1, l2, l3⟩ := hl
    obtain ⟨m1, m2, m3, m4⟩ := hm
    have a1 := tri i k l hik (Ne.symm l1) (Ne.symm l3)
    have a2 := tri j k l hjk (Ne.symm l2) (Ne.symm l3)
    have a3 := tri i k m hik (Ne.symm m1) (Ne.symm m3)
    have a4 := tri j k m hjk (Ne.symm m2) (Ne.symm m3)
    have a5 := tri i l m (Ne.symm l1) (Ne.symm m1) (Ne.symm m4)
    have a6 := tri j l m (Ne.symm l2) (Ne.symm m2) (Ne.symm m4)
    linarith
  refine ⟨s / 3, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hd]; simp only [third, if_true]; ring
  · obtain ⟨k, hk⟩ := exists_off h5 {i, j} (card_le_two.trans (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hk
    have b1 := tri i j k hij (Ne.symm hk.1) (Ne.symm hk.2)
    have b2 := same i j k hij (Ne.symm hk.1) (Ne.symm hk.2)
    have b3 := same i k j (Ne.symm hk.1) hij hk.2
    rw [hs k j] at b3
    simp only [third, hij, if_false]
    linarith

end Third

/-- Pulling back along a bijection preserves the property of being determined. -/
theorem Full.pull_id {V : Type} {t : ℝ} {r : V → V → ℝ} (h : Full t r) (x : V → Bool) :
    Full t (pull x id r) := by
  have inv : ∀ g : V → V → ℝ, pull x id (pull x id g) = g := by
    intro g
    rw [pull_pull]
    funext i j
    simp [pull, sg]
  intro g s hs hd hz
  have hm : Mat s g := ⟨hs, hd⟩
  obtain ⟨c, hc⟩ := h (pull x id g) s (hm.pull x id).symm (hm.pull x id).diag
    fun i j k a b c h0 => by
      rw [rho_pull]
      refine hz _ _ _ _ _ _ ?_
      rw [rho_pull, ← h0]
      simp only [id, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  refine ⟨c, fun i j => ?_⟩
  have := congrFun (congrFun (inv g) i) j
  rw [← this]
  unfold pull at hc ⊢
  simp only [id] at hc ⊢
  rw [hc]; ring

variable {n : ℕ}

theorem third_ray (h5 : 5 ≤ n) (x : Fin n → Bool) :
    Cone.Ray (En n) univ (slack 3 (pull x id third)) :=
  (ray_iff (by omega) (third_mat.pull x id)).2 ⟨by norm_num, third_nn.pull x id,
    Full.pull_id (third_full (by simpa using h5)) x⟩

/-! ### Pentagonal inequalities -/

theorem sum_sg {V : Type} (A : Finset V) (z : V → Bool) :
    ∑ i ∈ A, sg (z i) = (((A.card : ℤ) - 2 * ((A.filter fun i => z i = true).card : ℤ) : ℤ) : ℝ) := by
  have : ∀ i, sg (z i) = 1 - 2 * (if z i = true then (1 : ℝ) else 0) := fun i => by
    cases z i <;> norm_num [sg]
  rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum, sum_boole]
  push_cast; simp

/-- The pentagonal form on `A` with signs `x`. -/
def pent (A : Finset (Fin n)) (x : Fin n → Bool) : ℝ × (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun p => p.1 - ∑ i ∈ A, ∑ j ∈ A, sg (x i) * sg (x j) * p.2 i j
  map_add' := fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' := fun c p => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
      mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pent_cut {A : Finset (Fin n)} (hA : A.card = 5) (x y : Fin n → Bool) :
    pent A x (1, cutM y) ≤ 0 := by
  have h1 : ∑ i ∈ A, ∑ j ∈ A, sg (x i) * sg (x j) * cutM y i j =
      (∑ i ∈ A, sg (xor (x i) (y i))) * ∑ i ∈ A, sg (xor (x i) (y i)) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold cutM; rw [sg_xor, sg_xor]; ring
  show (1 : ℝ) - ∑ i ∈ A, ∑ j ∈ A, sg (x i) * sg (x j) * cutM y i j ≤ 0
  rw [h1, sum_sg A fun i => xor (x i) (y i), hA]
  set k : ℤ := ((5 : ℕ) : ℤ) - 2 * ((A.filter fun i => xor (x i) (y i) = true).card : ℤ) with hk
  have h2 : 1 ≤ k * k := by
    have : k ≠ 0 := by omega
    have h3 : 0 < k * k := mul_self_pos.2 this
    omega
  have : (1 : ℝ) ≤ (k : ℝ) * k := by exact_mod_cast h2
  linarith

/-- The value at a matrix that agrees on `A` with a multiple of a switched constant vector. -/
theorem pent_third {A : Finset (Fin n)} (hA : A.card = 5) (x : Fin n → Bool) {c t : ℝ} (hc : 0 < c)
    (ht : t = c * 3) {r : Fin n → Fin n → ℝ}
    (hr : ∀ i ∈ A, ∀ j ∈ A, r i j = c * (sg (x i) * sg (x j) * third i j)) :
    0 < pent A x (t, r) := by
  show 0 < t - ∑ i ∈ A, ∑ j ∈ A, sg (x i) * sg (x j) * r i j
  have h1 : ∑ i ∈ A, ∑ j ∈ A, sg (x i) * sg (x j) * r i j = ∑ i ∈ A, ∑ j ∈ A, c * third i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [hr i hi j hj]
    have e := sg_mul_self (x i)
    have e' := sg_mul_self (x j)
    linear_combination (c * third i j * sg (x j) * sg (x j)) * e + c * third i j * e'
  have h2 : ∀ i ∈ A, ∑ j ∈ A, c * third i j = c * (-1) := by
    intro i hi
    have h3 : ∀ j, (third i j : ℝ) = (if i = j then 4 else 0) - 1 := fun j => by
      unfold third; split_ifs <;> norm_num
    rw [← mul_sum, sum_congr rfl fun j _ => h3 j, sum_sub_distrib, sum_ite_eq, ite_eq_left hi,
      sum_const, hA]
    norm_num
  rw [h1, sum_congr rfl h2, sum_const, hA, ht]
  simp only [nsmul_eq_mul]
  push_cast; linarith

variable {K : Set (Finset (RowT 9))}

/-- Switched constant vectors that agree on five sites are linked. -/
theorem third_link_five (hK : Cone.Closed (En 9) univ (Cuts 9) K) (x y : Fin 9 → Bool)
    {A : Finset (Fin 9)} (hA : A.card = 5) (h : ∀ i ∈ A, x i = y i) :
    Cone.zset univ (slack 3 (pull x id third)) ∈ K ↔
      Cone.zset univ (slack 3 (pull y id third)) ∈ K := by
  refine link_form (by norm_num) (pent A x) (pent_cut hA x) hK (third_mat.pull x id)
    (third_mat.pull y id) (third_ray (by norm_num) x) (third_ray (by norm_num) y)
    (pent_third hA x one_pos (by norm_num) fun i _ j _ => ?_)
    (pent_third hA x one_pos (by norm_num) fun i hi j hj => ?_)
  · rw [one_mul]; rfl
  · rw [one_mul, h i hi, h j hj]; rfl

theorem third_link (hK : Cone.Closed (En 9) univ (Cuts 9) K) (x y : Fin 9 → Bool) :
    Cone.zset univ (slack 3 (pull x id third)) ∈ K ↔
      Cone.zset univ (slack 3 (pull y id third)) ∈ K := by
  let u : Fin 9 → Bool := fun i => if i.val < 5 then x i else y i
  let v : Fin 9 → Bool := fun i => if i.val < 4 then x i else y i
  refine (third_link_five hK x u (A := univ.filter fun i => i.val < 5) (by decide) fun i hi => ?_).trans
    ((third_link_five hK u v (A := {0, 1, 2, 3, 5}) (by decide) fun i hi => ?_).trans
    (third_link_five hK v y (A := univ.filter fun i => 4 ≤ i.val) (by decide) fun i hi => ?_))
  · simp only [mem_filter, mem_univ, true_and] at hi
    simp only [u, hi, if_true]
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [u, v]
  · simp only [mem_filter, mem_univ, true_and] at hi
    simp only [v, not_lt.2 hi, if_false]

/-! ### The induction on the number of distinct sites -/

/-- All rays with at most `m` distinct sites are cuts or linked to the constant vector. -/
def Claim (m : ℕ) : Prop :=
  ∀ K : Set (Finset (RowT 9)), Cone.Closed (En 9) univ (Cuts 9) K →
    ∀ (σ : Fin 9 → Bool) (π : Fin 9 → Fin m), Function.Surjective π → ∀ (t : ℝ)
      (r : Fin m → Fin m → ℝ), Mat t r → Cone.Ray (En 9) univ (slack t (pull σ π r)) →
      Cone.zset univ (slack t (pull σ π r)) ∉ Cuts 9 →
      (Cone.zset univ (slack t (pull σ π r)) ∈ K ↔
        Cone.zset univ (slack 3 (pull (fun _ => false) id third)) ∈ K)

theorem Nn.of_pull {V U : Type} {t : ℝ} {σ : V → Bool} {π : V → U}
    (hπ : Function.Surjective π) {r : U → U → ℝ} (h : Nn t (Met.pull σ π r)) : Nn t r := by
  obtain ⟨ι, hι⟩ := hπ.hasRightInverse
  intro i j k a b c
  have := h (ι i) (ι j) (ι k) (xor a (σ (ι i))) (xor b (σ (ι j))) (xor c (σ (ι k)))
  rw [rho_pull, hι, hι, hι] at this
  simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using this

theorem claim_five : Claim 5 := by
  intro K hK σ π hπ t r hm hR hnc
  obtain ⟨ht, hn, hf⟩ := (ray_iff (by norm_num) (hm.pull σ π)).1 hR
  have hR5 : Cone.Ray (En 5) univ (slack t r) :=
    (ray_iff (by norm_num) hm).2 ⟨ht, Nn.of_pull hπ hn, Full.of_pull hπ hf⟩
  obtain ⟨x, h | h⟩ := five hR5
  · -- a multiple of a cut
    exfalso
    obtain ⟨c, hc, h1, h2⟩ := prop_of_zset (by norm_num) hm (cutM_mat x) hR5 one_pos h
    refine hnc ⟨fun i => xor (σ i) (x (π i)), ?_⟩
    have e : slack t (pull σ π r) = c • slack 1 (cutM fun i => xor (σ i) (x (π i))) := by
      rw [← slack_mul, h1]
      congr 1
      funext i j
      unfold pull cutM
      rw [h2, sg_xor, sg_xor]
      unfold cutM; ring
    exact Cone.zset_of_mul (a := c) hR.ne fun q _ => by rw [e]; rfl
  · obtain ⟨c, hc, h1, h2⟩ := prop_of_zset (by norm_num) hm (third_mat.pull x id) hR5
      (by norm_num) h
    obtain ⟨ι, hι⟩ := hπ.hasRightInverse
    have hinj : Function.Injective ι := hι.injective
    let y : Fin 9 → Bool := fun i => xor (σ i) (x (π i))
    have hA : (univ.image ι).card = 5 := by rw [card_image_of_injective _ hinj]; rfl
    refine (link_form (by norm_num) (pent (univ.image ι) y) (pent_cut hA y) hK (hm.pull σ π)
      (third_mat.pull y id) hR (third_ray (by norm_num) y)
      (pent_third hA y hc h1 fun i hi j hj => ?_)
      (pent_third hA y one_pos (by norm_num) fun i _ j _ => by rw [one_mul]; rfl)).trans
      (third_link hK y _)
    obtain ⟨a, _, rfl⟩ := mem_image.1 hi
    obtain ⟨b, _, rfl⟩ := mem_image.1 hj
    unfold pull
    simp only [y, hι a, hι b, h2, sg_xor, pull, id, third, hinj.eq_iff]
    ring

/-- A map that removes the site `l`, with a chosen value at `l`. -/
theorem exists_collapse {m : ℕ} (l : Fin (m + 1)) (o : Fin m) :
    ∃ col : Fin (m + 1) → Fin m, col l = o ∧ ∀ y, col (l.succAbove y) = y := by
  classical
  refine ⟨fun x => if h : x = l then o else (Fin.exists_succAbove_eq h).choose, by simp, fun y => ?_⟩
  have h : l.succAbove y ≠ l := Fin.succAbove_ne l y
  simp only [h, dite_false]
  exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq h).choose_spec

theorem claim_succ {m : ℕ} (h5 : 5 ≤ m) (h9 : m + 1 ≤ 9) (ih : Claim m) : Claim (m + 1) := by
  classical
  intro K hK σ π hπ t r hm hR hnc
  obtain ⟨ht, hn, hf⟩ := (ray_iff (by norm_num) (hm.pull σ π)).1 hR
  have hn' := Nn.of_pull hπ hn
  have hf' := Full.of_pull hπ hf
  by_cases hdup : ∃ i j, i ≠ j ∧ t ≤ |r i j|
  · -- a repeated site
    obtain ⟨l, j, hlj, h⟩ := hdup
    have h1 : |r l j| = t := le_antisymm (hn'.abs_le hm l j) h
    obtain ⟨s, hs⟩ : ∃ s, r l j = sg s * t := by
      rcases (abs_eq ht.le).1 h1 with h | h
      · exact ⟨false, by rw [h]; simp [sg]⟩
      · exact ⟨true, by rw [h]; simp [sg]⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hlj)
    obtain ⟨col, hc1, hc2⟩ := exists_collapse l j'
    have hd := fun k => hn'.dup hs k
    have hcol : ∀ x, x ≠ l → l.succAbove (col x) = x := fun x hx => by
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [hc2]
    let τ : Fin (m + 1) → Bool := fun x => if x = l then s else false
    let r' : Fin m → Fin m → ℝ := fun a b => r (l.succAbove a) (l.succAbove b)
    have e : r = pull τ col r' := by
      funext x y
      simp only [pull, τ, r']
      by_cases hx : x = l <;> by_cases hy : y = l
      · subst hx; subst hy
        simp only [if_true, hc1, sg_mul_self, one_mul, hm.diag]
      · subst hx
        simp only [if_true, hy, if_false, hc1, hcol y hy, hd y]
        simp [sg]
      · subst hy
        simp only [if_true, hx, if_false, hc1, hcol x hx]
        rw [hm.symm, hd x, hm.symm]; simp [sg]
      · simp only [hx, hy, if_false, hcol x hx, hcol y hy]
        simp [sg]
    have hm' : Mat t r' := ⟨fun a b => hm.symm _ _, fun a => hm.diag _⟩
    have e' : pull σ π r = pull (fun i => xor (σ i) (τ (π i))) (col ∘ π) r' := by
      conv_lhs => rw [e]
      exact pull_pull _ _ _ _ _
    have hs' : Function.Surjective (col ∘ π) :=
      Function.Surjective.comp (fun y => ⟨_, hc2 y⟩) hπ
    rw [e'] at hR hnc ⊢
    exact ih K hK _ _ hs' t r' hm' hR hnc
  -- no repeated site: some proper subset has no law
  push Not at hdup
  have hob : ∃ A : Finset (Fin (m + 1)), A.card < m + 1 ∧ ¬ ∃ p, Law r A p := by
    by_contra h
    push Not at h
    refine obstruction hm.symm hm.diag ht hdup (by simp; omega) (by simp; omega) (fun A hA => ?_) hf'
    exact h A (by simpa using hA)
  obtain ⟨A, hA, hno⟩ := hob
  have hAne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hno ⟨fun _ => 0, ⟨fun _ => le_rfl, by simp⟩⟩
  obtain ⟨c, hc1, hc2⟩ := farkas ht hm.diag hAne hno
  obtain ⟨l, hl⟩ : ∃ l, l ∉ A := by
    by_contra h
    push Not at h
    have := card_le_card (s := univ) (t := A) fun x _ => h x
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨ι, hι⟩ := hπ.hasRightInverse
  -- the form on nine sites
  let φ : ℝ × (Fin 9 → Fin 9 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => form A c fun x y => sg (σ (ι x)) * sg (σ (ι y)) * p.2 (ι x) (ι y)
      map_add' := fun p q => by
        simp only [form, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun a p => by
        simp only [form, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring }
  have hφ : ∀ s g, φ (s, pull σ π g) = form A c g := by
    intro s g
    show form A c (fun x y => sg (σ (ι x)) * sg (σ (ι y)) * pull σ π g (ι x) (ι y)) = _
    congr 1
    funext x y
    exact (pull_section hι g x y).symm
  have hφc : ∀ x, φ (1, cutM x) ≤ 0 := by
    intro x
    refine le_of_eq_of_le ?_ (hc1 fun i => xor (σ (ι i)) (x (ι i)))
    show form A c (fun a b => sg (σ (ι a)) * sg (σ (ι b)) * cutM x (ι a) (ι b)) = _
    congr 1
    funext a b
    unfold cutM; rw [sg_xor, sg_xor]; ring
  -- replace the site `l` by a copy of another one
  obtain ⟨col, -, hcol⟩ := exists_collapse l ⟨0, by omega⟩
  let r' : Fin m → Fin m → ℝ := fun a b => r (l.succAbove a) (l.succAbove b)
  have hm' : Mat t r' := ⟨fun a b => hm.symm _ _, fun a => hm.diag _⟩
  have hn'' : Nn t r' := fun i j k a b c => hn' _ _ _ a b c
  let g : Fin (m + 1) → Fin (m + 1) → ℝ := pull (fun _ => false) col r'
  have hg : form A c g = form A c r := by
    unfold form
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have : ∀ x ∈ A, l.succAbove (col x) = x := fun x hx => by
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (x := x) (y := l) fun h => hl (h ▸ hx)
      rw [hcol]
    simp only [g, pull, r', this i hi, this j hj]
    simp [sg]
  have hmg : Mat t (pull σ π g) := (hm'.pull _ _).pull _ _
  have hng : Nn t (pull σ π g) := (hn''.pull _ _).pull _ _
  obtain ⟨s, h, hmh, hRh, hph, hz⟩ := form_ray (by norm_num) φ hmg hng (by rw [hφ, hg]; exact hc2)
  have e : pull σ π g = pull (fun i => xor (σ i) false) (col ∘ π) r' := pull_pull _ _ _ _ _
  rw [e] at hz
  have hs' : Function.Surjective (col ∘ π) :=
    Function.Surjective.comp (fun y => ⟨_, hcol y⟩) hπ
  obtain ⟨r1, hm1, rfl⟩ := pull_of_tight hs' hm' hmh hz
  refine (link_form (by norm_num) φ hφc hK (hm.pull σ π) hmh hR hRh (by rw [hφ]; exact hc2)
    hph).trans (ih K hK _ _ hs' s r1 hm1 hRh fun hcut => ?_)
  exact absurd (form_cut (by norm_num) φ hφc hmh hRh hcut) (not_le.2 hph)

theorem claim_nine : Claim 9 :=
  claim_succ (by norm_num) (by norm_num) (claim_succ (by norm_num) (by norm_num)
    (claim_succ (by norm_num) (by norm_num) (claim_succ (by norm_num) (by norm_num) claim_five)))

/-- **Connectivity away from cuts.** -/
theorem conn_cuts : Cone.Conn (En 9) univ (Cuts 9) := by
  have key : ∀ K, Cone.Closed (En 9) univ (Cuts 9) K → ∀ u, Cone.Ray (En 9) univ u →
      Cone.zset univ u ∉ Cuts 9 → (Cone.zset univ u ∈ K ↔
        Cone.zset univ (slack 3 (pull (fun _ => false) id third)) ∈ K) := by
    intro K hK u hu hnc
    obtain ⟨t, r, hm, rfl⟩ := mem_En.1 hu.mem
    have e : pull (fun _ => false) id r = r := by funext i j; simp [pull, sg]
    rw [← e] at hu hnc ⊢
    exact claim_nine K hK _ id Function.surjective_id t r hm hu hnc
  rintro K hK ⟨k, hk, hkK, hkB⟩ u hu
  by_cases h : Cone.zset univ u ∈ Cuts 9
  · exact Or.inr h
  · exact Or.inl ((key K hK u hu h).2 ((key K hK k hk hkB).1 hkK))

end NineSites.Met
