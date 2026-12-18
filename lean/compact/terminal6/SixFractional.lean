import SixRouting
import SixAmounts
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace SixRouting

structure FractionalPacket (W : Type) where
  k : K
  mass : W
  cost : Nat
  walk : Walk (dem k).1 (dem k).2 cost

namespace Amounts
variable {W : Type} (L : Amounts W)

def fractionalServed (ps : List (FractionalPacket W)) (j : K) : W :=
  L.total ps (fun p => if j = p.k then p.mass else L.z)

def fractionalUsed (ps : List (FractionalPacket W)) (e : E) : W :=
  L.total ps (fun p => L.copies (p.walk.uses e) p.mass)

theorem fractionalRevenue (ps : List (FractionalPacket W)) :
    L.total (List.finRange 3) (fun j => L.copies 7 (L.fractionalServed ps j)) =
    L.total ps (fun p => L.copies 7 p.mass) := by
  simp only [fractionalServed, copies_total]
  rw [swap]
  apply L.total_congr
  intro p _
  have hf (j : K) :
      L.copies 7 (if j = p.k then p.mass else L.z) =
      L.copies (7 * single p.k j) p.mass := by
    by_cases h : j = p.k
    · simp [h, single]
    · simp [h, Ne.symm h, single, copies, total_empty, nil]
  simp only [hf, copies_sum]
  have h := commodityOne p.k
  unfold tally at h
  rw [h]

theorem fractionalCharges (ps : List (FractionalPacket W)) :
    L.total (List.finRange 44) (fun j => L.copies (price j) (L.fractionalUsed ps j)) =
    L.total ps (fun p => L.copies p.cost p.mass) := by
  simp only [fractionalUsed, copies_total]
  rw [swap]
  apply L.total_congr
  intro p _
  simp only [copies_mul, copies_sum]
  have h := wireMass p.walk
  unfold tally at h
  rw [h]

/-- Fractional weak duality, including arbitrary nonnegative real weights,
    with no discretization: take W to be the nonnegative reals, add to be
    ordinary addition, and copies n w to be n*w. The theorem is fully
    polymorphic in this standard ordered additive weight interface. -/
theorem fractional_routing_upper (ps : List (FractionalPacket W)) (r u : W)
    (demands : ∀ k, L.le r (L.fractionalServed ps k))
    (caps : ∀ e, L.le (L.fractionalUsed ps e) (L.copies (cap e) u)) :
    L.le (L.copies 21 r) (L.copies 82 u) := by
  have h21 : ((List.finRange 3).map (fun _ => (7 : Nat))).sum = 21 := by decide
  have a : L.le (L.copies 21 r) (L.total ps (fun p => L.copies 7 p.mass)) := by
    rw [← h21, ← copies_sum, ← L.fractionalRevenue ps]
    apply L.total_le
    intro j _
    apply L.total_le
    intro _ _
    exact demands j
  have b : L.le (L.total ps (fun p => L.copies 7 p.mass))
      (L.total ps (fun p => L.copies p.cost p.mass)) := by
    apply L.total_le
    intro p _
    exact L.copies_mono (pathMinimum p.k p.walk) p.mass
  have c : L.le (L.total ps (fun p => L.copies p.cost p.mass)) (L.copies 82 u) := by
    rw [← L.fractionalCharges ps, ← price_capacity, ← copies_sum]
    apply L.total_le
    intro j _
    rw [← copies_mul]
    apply L.total_le
    intro _ _
    exact caps j
  exact L.trans a (L.trans b c)
end Amounts
end SixRouting
#print axioms SixRouting.Amounts.fractional_routing_upper

