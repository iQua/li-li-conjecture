import NineSites.CensusOrbit
import Mathlib.Data.UInt

set_option autoImplicit false

/-! # Different points of the list lie in different orbits -/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-! ### The invariant -/

theorem sumI_eq (f : ℕ → ℤ) : sumI f = ∑ i : Fin 9, f i := by
  simp only [sumI, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, univ_eq_empty, sum_empty]
  ring

theorem sumW_eq (f : ℕ → UInt64) : sumW f = ∑ i : Fin 9, f i := by
  simp only [sumW, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, univ_eq_empty, sum_empty, add_zero]
  simp only [add_assoc]
  rfl

/-- The square of the matrix of a point. -/
def sq (x : Array Int) (i j : Fin 9) : ℤ := ∑ k : Fin 9, cell x i k * cell x k j

/-- The cube of the matrix of a point. -/
def cube (x : Array Int) (i j : Fin 9) : ℤ := ∑ k : Fin 9, sq x i k * cell x k j

theorem siteKey_eq (x : Array Int) (i : Fin 9) :
    siteKey x i = mix (∑ j : Fin 9, blend (cell x i j) (sq x i j) (cube x i j)) := by
  have h : ∀ j : Fin 9, ((Array.range 9).map fun j => sumI fun k => cell x i k * cell x k j).getD j 0 =
      sq x i j := fun j => by
    rw [getD_lt _ _ (by simp)]
    simp only [Array.getElem_map, Array.getElem_range]
    exact sumI_eq _
  have h' : ∀ j : Fin 9, (sumI fun k => ((Array.range 9).map fun j =>
      sumI fun k => cell x i k * cell x k j).getD k 0 * cell x k j) = cube x i j := fun j => by
    rw [sumI_eq]
    exact sum_congr rfl fun k _ => by rw [h]
  unfold siteKey
  simp only []
  rw [sumW_eq]
  exact congrArg mix (sum_congr rfl fun j _ => by rw [h, h'])

theorem key_eq (x : Array Int) :
    key x = ∑ i : Fin 9, mix (∑ j : Fin 9, blend (cell x i j) (sq x i j) (cube x i j)) := by
  unfold key
  rw [sumW_eq]
  exact sum_congr rfl fun i _ => siteKey_eq x i

/-- The sign as an integer. -/
def sgZ (b : Bool) : ℤ := if b then -1 else 1

theorem sgZ_mul_self (b : Bool) : sgZ b * sgZ b = 1 := by cases b <;> rfl

theorem blend_sign (a b : Bool) (r q c : ℤ) :
    blend (sgZ a * sgZ b * r) (sgZ a * sgZ b * q) (sgZ a * sgZ b * c) = blend r q c := by
  have h : sgZ a * sgZ b = 1 ∨ sgZ a * sgZ b = -1 := by cases a <;> cases b <;> simp [sgZ]
  rcases h with h | h
  · rw [h, one_mul, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul, neg_one_mul]
    unfold blend
    rw [neg_mul_neg, neg_mul_neg, Int.natAbs_neg, Int.natAbs_neg]

theorem key_inv {x y : Array Int} (σ : Fin 9 → Bool) (π : Equiv.Perm (Fin 9))
    (h : ∀ i j : Fin 9, cell y i j = sgZ (σ i) * sgZ (σ j) * cell x (π i) (π j)) : key y = key x := by
  have h2 : ∀ i j, sq y i j = sgZ (σ i) * sgZ (σ j) * sq x (π i) (π j) := fun i j => by
    unfold sq
    rw [← Equiv.sum_comp π fun k : Fin 9 => cell x (π i) k * cell x k (π j), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [h, h]
    linear_combination (sgZ (σ i) * sgZ (σ j) * cell x (π i) (π k) * cell x (π k) (π j)) *
      sgZ_mul_self (σ k)
  have h3 : ∀ i j, cube y i j = sgZ (σ i) * sgZ (σ j) * cube x (π i) (π j) := fun i j => by
    unfold cube
    rw [← Equiv.sum_comp π fun k : Fin 9 => sq x (π i) k * cell x k (π j), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [h, h2]
    linear_combination (sgZ (σ i) * sgZ (σ j) * sq x (π i) (π k) * cell x (π k) (π j)) *
      sgZ_mul_self (σ k)
  rw [key_eq, key_eq, ← Equiv.sum_comp π fun i : Fin 9 =>
    mix (∑ j : Fin 9, blend (cell x i j) (sq x i j) (cube x i j))]
  refine sum_congr rfl fun i _ => congrArg mix ?_
  rw [← Equiv.sum_comp π fun j : Fin 9 => blend (cell x (π i) j) (sq x (π i) j) (cube x (π i) j)]
  exact sum_congr rfl fun j _ => by rw [h, h2, h3, blend_sign]

/-! ### Points without a common divisor -/

theorem dvd_of_primitive {x : Array Int} (h : primitive x = true) {a m : ℕ}
    (hd : ∀ p < 37, a ∣ m * (x.getD p 0).natAbs) : a ∣ m := by
  have key : ∀ (l : List ℕ) (g : ℕ), (∀ p ∈ l, p < 37) → a ∣ m * g →
      a ∣ m * l.foldl (fun g p => Nat.gcd g (x.getD p 0).natAbs) g := by
    intro l
    induction l with
    | nil => exact fun g _ h => h
    | cons p l ih =>
      intro g hl hg
      refine ih _ (fun q hq => hl q (by simp [hq])) ?_
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd hg (hd p (hl p (by simp)))
  have h1 := key (List.range 37) 0 (fun p hp => List.mem_range.1 hp) (by simp)
  rwa [eq_of_beq h, mul_one] at h1

theorem dvd_of_cells {x : Array Int} (h : primitive x = true) {a m : ℕ}
    (hd : ∀ i j : Fin 9, a ∣ m * (cell x i j).natAbs) : a ∣ m := by
  refine dvd_of_primitive h fun p hp => ?_
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · have := hd 0 0
    simpa [cell, place] using this
  · obtain ⟨i, j, -, e⟩ := place_cover ⟨p - 1, by omega⟩
    have h1 := hd i j
    have e' : p - 1 + 1 = p := by omega
    simp only [e'] at e
    rw [cell, e] at h1
    exact h1

theorem key_of_orbit {x y : Array Int} (hx : Cone.Ray (En 9) univ (vecOf 9 x))
    (hy : Cone.Ray (En 9) univ (vecOf 9 y)) (px : primitive x = true) (py : primitive y = true)
    {Z : Finset (RowT 9)} (h1 : Z ∈ orbitF x) (h2 : Z ∈ orbitF y) : key x = key y := by
  classical
  obtain ⟨g, -, e1⟩ := mem_image.1 h1
  obtain ⟨h, -, e2⟩ := mem_image.1 h2
  -- one relabeling takes `x` to a multiple of `y`
  obtain ⟨τ, ρ, hρ, e3⟩ := pull_inv h.2.bijective h.1 (pull g.1 g.2 (matOf 9 x))
  set k : Grp := comb (τ, Equiv.ofBijective ρ hρ) g with hk
  have e4 : pull k.1 k.2 (matOf 9 x) = pull τ ρ (pull g.1 g.2 (matOf 9 x)) := pull_comb _ _ _
  obtain ⟨c, hc, h3, h4⟩ := ray_eq ((matOf_mat 9 x).pull g.1 g.2) ((matOf_mat 9 y).pull h.1 h.2)
    (act_ray hx g) (act_ray hy h) (e2.trans e1.symm)
  have h5 : matOf 9 y = fun i j => c * pull k.1 k.2 (matOf 9 x) i j := by
    refine pull_inj h ?_
    funext i j
    rw [h4, ← e3, ← e4]
    simp only [pull]; ring
  have tx := ((ray_iff (by norm_num) (matOf_mat 9 x)).1 hx).1
  have ty := ((ray_iff (by norm_num) (matOf_mat 9 y)).1 hy).1
  have tx' : 0 < x.getD 0 0 := by exact_mod_cast tx
  have ty' : 0 < y.getD 0 0 := by exact_mod_cast ty
  have h6 : ∀ i j : Fin 9, x.getD 0 0 * cell y i j =
      y.getD 0 0 * (sgZ (k.1 i) * sgZ (k.1 j) * cell x (k.2 i) (k.2 j)) := fun i j => by
    have h7 := congrFun (congrFun h5 i) j
    have h8 : ∀ b : Bool, ((sgZ b : ℤ) : ℝ) = Mom.sg b := fun b => by cases b <;> simp [sgZ, Mom.sg]
    have : (x.getD 0 0 : ℝ) * (cell y i j : ℤ) =
        (y.getD 0 0 : ℝ) * (((sgZ (k.1 i) : ℤ) : ℝ) * ((sgZ (k.1 j) : ℤ) : ℝ) *
          (cell x (k.2 i) (k.2 j) : ℤ)) := by
      rw [cell_mat, cell_mat, h8, h8, h7, h3]
      simp only [pull]; ring
    exact_mod_cast this
  have habs : ∀ i j : Fin 9, (x.getD 0 0).natAbs * (cell y i j).natAbs =
      (y.getD 0 0).natAbs * (cell x (k.2 i) (k.2 j)).natAbs := fun i j => by
    have h7 := congrArg Int.natAbs (h6 i j)
    have h8 : ∀ b : Bool, (sgZ b).natAbs = 1 := fun b => by cases b <;> rfl
    simpa [Int.natAbs_mul, h8] using h7
  have d1 : (y.getD 0 0).natAbs ∣ (x.getD 0 0).natAbs :=
    dvd_of_cells py fun i j => ⟨_, habs i j⟩
  have d2 : (x.getD 0 0).natAbs ∣ (y.getD 0 0).natAbs := by
    refine dvd_of_cells px fun i j => ?_
    have := habs (k.2.symm i) (k.2.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact ⟨_, this.symm⟩
  have d3 : x.getD 0 0 = y.getD 0 0 := by
    have := Nat.dvd_antisymm d1 d2
    omega
  refine (key_inv k.1 k.2 fun i j => ?_).symm
  have h7 := h6 i j
  rw [← d3] at h7
  exact mul_left_cancel₀ tx'.ne' h7

/-! ### The list -/

theorem ascending_pairwise : ∀ l : List UInt64, ascending l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    rw [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := ascending_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) h1
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact UInt64.lt_trans h.1 (List.rel_of_pairwise_cons h1 hc)

theorem keys_nodup {data : Array (Array Int)} (h : distinct data = true) :
    (∀ i < data.size, primitive (data.getD i #[]) = true) ∧
      ∀ i < data.size, ∀ j < data.size, key (data.getD i #[]) = key (data.getD j #[]) → i = j := by
  rw [distinct, Bool.and_eq_true, List.all_eq_true] at h
  have h1 : (data.toList.map key).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.1 ((ascending_pairwise _ h.2).imp fun h => UInt64.ne_of_lt h)
  refine ⟨fun i hi => h.1 _ (by rw [getD_lt _ _ hi]; simp), fun i hi j hj e => ?_⟩
  rw [getD_lt _ _ hi, getD_lt _ _ hj] at e
  have h2 := (List.Nodup.getElem_inj_iff h1 (i := i) (j := j) (hi := by simpa using hi)
    (hj := by simpa using hj)).1
  exact h2 (by simpa using e)

end NineSites.Topo
