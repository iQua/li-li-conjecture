import SixBounds
import SixCuts
import SixFrames
import SixPlane
import HybridLinear

/-!
Two positive traffic matrices on the same 56-site planar bipartite graph.
They have the same 168 ordered terminal pairs and the same multiset of
(weight, distance) at each source and at each destination. Both fractional
routing optima are 663/664. Their zero-error coding suprema are 1 and
663/664 for fixed direction schedules on shared undirected edges.

All link capacities have been multiplied by 83. A session of weight w/13
carries w*k symbols in t rounds, giving normalized rate 13*k/(83*t).
-/

namespace SixFans
open ThreeFans

def payload (a k i : Nat) := wt a 13 i * k

theorem code_A (n : Nat) :
    Binary supply (payload 1 (n * 3652)) ((n+3) * 572) := by
  apply Plan.realizes first_ready n _ _ _ rfl
  intro i hi
  rw [Plan.blockSize, first_bits i (List.mem_range.mpr hi), Nat.mul_left_comm]
  rfl

theorem code_B (n : Nat) :
    Binary supply (payload 12 (n * 102)) ((n+3) * 16) := by
  apply Plan.realizes second_ready n _ _ _ rfl
  intro i hi
  rw [Plan.blockSize, second_bits i (List.mem_range.mpr hi), Nat.mul_left_comm]
  rfl

/-- An upper bound for any finite alphabet and cofinal binary linear
witnesses give the two directions of the supremum statement. -/
structure Capacity (a p q : Nat) : Prop where
  positive : 0 < q
  upper : ∀ k t (A : Type) m, Alphabet A m → FixedCode A supply (payload a k) t →
    q * (13*k) ≤ p * (83*t)
  lower : ∀ x y : Nat, x*q < y*p →
    ∃ k t, 0 < t ∧ x * (83*t) < y * (13*k) ∧ Binary supply (payload a k) t

theorem approach {a p q u m c : Nat}
    (hu : 13 * u = c * p) (hm : 83 * m = c * q) (hc : 0 < c) (hd : 0 < m)
    (codes : ∀ n, Binary supply (payload a (n*u)) ((n+3)*m))
    (x y : Nat) (h : x*q < y*p) :
    ∃ k t, 0 < t ∧ x * (83*t) < y * (13*k) ∧ Binary supply (payload a k) t := by
  obtain ⟨n, _, hn⟩ := amortize h
  refine ⟨n*u, (n+3)*m, Nat.mul_pos (by omega) hd, ?_, codes n⟩
  rw [Nat.mul_left_comm 83, Nat.mul_left_comm 13, hm, hu, Nat.mul_left_comm (n+3) c,
    Nat.mul_left_comm n c, Nat.mul_left_comm x c, Nat.mul_left_comm y c]
  exact Nat.mul_lt_mul_of_pos_left hn hc

theorem capacity_A : Capacity 1 1 1 where
  positive := by decide
  upper := by
    intro k t A m alphabet code
    simpa only [Nat.one_mul] using fixed_cut_A k t A m alphabet code
  lower := approach (c := 47476) (by decide) (by decide) (by decide) (by decide) code_A

theorem capacity_B : Capacity 12 663 664 where
  positive := by decide
  upper := fixed_cut_B
  lower := approach (c := 2) (by decide) (by decide) (by decide) (by decide) code_B

def bitsA := 1990 * 3652
def timeA := (1990 + 3) * 572

theorem no_match {W : Type} (L : Amounts W) (v : W) (pos : PositiveUnit L v)
    (ps : List (Shipment W)) :
    ¬ WeightedFeasible L 1 ps (L.copies bitsA v) (L.copies timeA v) :=
  no_routing_A_scaled L v pos bitsA timeA (by decide) (by decide) ps

theorem no_code_B (A : Type) (m : Nat) (alphabet : Alphabet A m) :
    ¬ Nonempty (FixedCode A supply (payload 12 bitsA) timeA) := by
  rintro ⟨c⟩
  exact (by decide : ¬ 664 * (13*bitsA) ≤ 663 * (83*timeA))
    (capacity_B.upper bitsA timeA A m alphabet c)

structure MatchedSeparation : Prop where
  size : supply.sites = 56 ∧ supply.links.length = 103 ∧ supply.inputs = 168
  drawing : DrawingChecks SixFans.drawing ∧ SixFans.drawing.links = supply.links
  bipartite : (supply.links.all fun e => near e.u != near e.v) = true
  terminals : supply.demands.size = 168 ∧ supply.demands.toList.map pair = specifiedPairs ∧
    (supply.demands.toList.map pair).Nodup
  prices : ShortestPrices
  matching : ∀ out i, i < 168 → agreement out i
  weights : (supply.ids.map (wt 1 13)).sum = 2028 ∧
    (supply.ids.map (wt 12 13)).sum = 2028 ∧ wt 1 13 18 ≠ wt 12 13 18
  routing : ExactRouting 1 663 664 ∧ ExactRouting 12 663 664
  coding : Capacity 1 1 1 ∧ Capacity 12 663 664
  finite : Binary supply (payload 1 bitsA) timeA
  rate : 1993 * (13*bitsA) = 1990 * (83*timeA) ∧ 663 * 1993 + 1 = 664 * 1990
  strict : 663 * (83*timeA) < 664 * (13*bitsA)
  obstruction : ∀ {W : Type} (L : Amounts W) (v : W), PositiveUnit L v →
    ∀ ps, ¬ WeightedFeasible L 1 ps (L.copies bitsA v) (L.copies timeA v)
  different : ∀ A m, Alphabet A m → ¬ Nonempty (FixedCode A supply (payload 12 bitsA) timeA)

theorem matched_separation : MatchedSeparation where
  size := ⟨rfl, shape.1, rfl⟩
  drawing := ⟨plane_checks, rfl⟩
  bipartite := sides
  terminals := ⟨shape.2.1, shape.2.2.2.2.1, shape.2.2.2.2.2⟩
  prices := shortest_prices
  matching := matched
  weights := ⟨total.1, total.2.1, by decide +kernel⟩
  routing := ⟨routing_A, routing_B⟩
  coding := ⟨capacity_A, capacity_B⟩
  finite := code_A 1990
  rate := by decide
  strict := by decide
  obstruction := no_match
  different := no_code_B

#print axioms matched_separation

end SixFans
