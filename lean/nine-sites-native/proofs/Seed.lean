import Endpoints
import NineSites.Assembly

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# A starting point

The supplementary point and its nine neighbor representatives have different normalized
fourth moments. Deleting any nine orbits must leave at least one of the ten.
-/
namespace NineSites.Supplement.Seed
open Finset NineSites.Topo NineSites.Cone NineSites.Met NineSites.Mom

abbrev I := Fin 9

/-- For a symmetric matrix this is the trace of its fourth power. -/
def fourth (r : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, (∑ k, r i k * r j k) ^ 2

theorem fourth_pull (r : I → I → ℝ) (σ : I → Bool) {π : I → I}
    (hπ : Function.Bijective π) :
    fourth (pull σ π r) = fourth r := by
  let e := Equiv.ofBijective π hπ
  have key (i j : I) : (∑ k, pull σ π r i k * pull σ π r j k) =
      (Mom.sg (σ i) * Mom.sg (σ j)) * (∑ k, r (π i) k * r (π j) k) := by
    rw [← e.sum_comp (fun k => r (π i) k * r (π j) k), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hs := sg_mul_self (σ k)
    change Mom.sg (σ i) * Mom.sg (σ k) * r (π i) (π k) * (Mom.sg (σ j) * Mom.sg (σ k) * r (π j) (π k)) =
      Mom.sg (σ i) * Mom.sg (σ j) * (r (π i) (π k) * r (π j) (π k))
    linear_combination Mom.sg (σ i) * Mom.sg (σ j) * r (π i) (π k) * r (π j) (π k) * hs
  unfold fourth
  conv_rhs => rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← e.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  rw [key i j, mul_pow, mul_pow, sq (Mom.sg _), sq (Mom.sg _),
      sg_mul_self, sg_mul_self, one_mul, one_mul]
  rfl

theorem fourth_mul (r : I → I → ℝ) (a : ℝ) :
    fourth (fun i j => a * r i j) = a ^ 4 * fourth r := by
  unfold fourth
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : (∑ k, a * r i k * (a * r j k)) = a ^ 2 * ∑ k, r i k * r j k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [h, mul_pow]
  ring

def coord (x : Array Int) (i j : I) : ℤ :=
  if i = j then x.getD 0 0 else if i < j then x.getD (entry i j) 0 else x.getD (entry j i) 0

def moment (x : Array Int) : ℤ :=
  ∑ i : I, ∑ j : I, (∑ k : I, coord x i k * coord x j k) ^ 2

def value (x : Array Int) : ℚ := (moment x : ℚ) / (x.getD 0 0 : ℚ)^4

theorem value_eq (x : Array Int) :
    (value x : ℝ) = fourth (matOf 9 x) / (x.getD 0 0 : ℝ)^4 := by
  simp only [value, moment, coord, fourth, matOf]
  push_cast
  rfl

theorem invariant {x y : Array Int} (hx : Cone.Ray (En 9) univ (vecOf 9 x))
    (hy : Cone.Ray (En 9) univ (vecOf 9 y)) (h : zset univ (vecOf 9 x) ∈ Orbit y) :
    value x = value y := by
  obtain ⟨σ, π, hπ, hz⟩ := h
  have hp := ((ray_iff (by decide) (matOf_mat 9 y)).mp hy).1
  obtain ⟨a, ha, ht, hm⟩ := prop_of_zset (by decide) (matOf_mat 9 x)
    ((matOf_mat 9 y).pull σ π) hx hp hz
  apply Rat.cast_injective (α := ℝ)
  rw [value_eq, value_eq, ht, funext (fun i => funext (hm i)), fourth_mul,
      fourth_pull _ _ hπ, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]

def examples : List (Array Int) := point :: Fan.numbers.map Fan.representative

theorem ten : (examples.map value).toFinset.card = 10 := by decide +kernel

theorem escape {data : Array (Array Int)} (H : Finset ℕ) (hH : H.card = 9)
    (hlt : ∀ i ∈ H, i < data.size)
    (hx : ∀ x ∈ examples, ∃ i < data.size, data.getD i #[] = x)
    (hr : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[]))) :
    ∃ i < data.size, i ∉ H ∧
      zset univ (vecOf 9 (data.getD i #[])) ∉ Orbits data {j | j ∈ H} := by
  classical
  by_contra h
  have sub : (examples.map value).toFinset ⊆ H.image (fun j => value (data.getD j #[])) := by
    intro a ha
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨i, hi, rfl⟩ := hx x hx'
    have hz : zset univ (vecOf 9 (data.getD i #[])) ∈ Orbits data {j | j ∈ H} := by
      by_cases hiH : i ∈ H
      · exact ⟨i, hiH, self_orbit _⟩
      exact Classical.byContradiction fun h' => h ⟨i, hi, hiH, h'⟩
    obtain ⟨j, hj, hj'⟩ := hz
    have hjlt := hlt j hj
    exact mem_image.mpr ⟨j, hj, (invariant (hr i hi) (hr j hjlt) hj').symm⟩
  have h1 := (card_le_card sub).trans card_image_le
  rw [ten, hH] at h1
  omega

#print axioms escape
#print axioms ten
#print axioms invariant

end NineSites.Supplement.Seed
