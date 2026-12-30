import Apex21Routing

namespace Apex21

private def hop (a v : V) (e : E) {b : V} {c : Nat} (p : Walk v b c)
    (h : edge e = (a, v) ∨ edge e = (v, a) := by decide) : Walk a b (price e + c) :=
  .step e h p

private def ship (k : K) (w : Nat) {c : Nat} (p : Walk (dem k).1 (dem k).2 c) :
    Shipment Nat := ⟨k, w, c, p⟩

/-- Forty paths. Weights are in sixtieths of one edge capacity. -/
def packing : List (Shipment Nat) := [
  ship 0 40 (hop 4 7 10 (hop 7 13 17 (hop 13 15 29 (.nil 15)))),
  ship 0 5 (hop 4 11 11 (hop 11 16 26 (hop 16 17 32 (hop 17 15 31 (.nil 15))))),
  ship 0 5 (hop 4 3 7 (hop 3 5 8 (hop 5 9 12 (hop 9 15 21 (.nil 15))))),
  ship 0 8 (hop 4 6 9 (hop 6 10 14 (hop 10 14 23 (hop 14 15 30 (.nil 15))))),
  ship 1 12 (hop 4 11 11 (hop 11 12 25 (hop 12 18 28 (.nil 18)))),
  ship 1 32 (hop 4 6 9 (hop 6 12 15 (hop 12 18 28 (.nil 18)))),
  ship 1 6 (hop 4 6 9 (hop 6 10 14 (hop 10 18 24 (.nil 18)))),
  ship 1 8 (hop 4 11 11 (hop 11 10 22 (hop 10 18 24 (.nil 18)))),
  ship 2 12 (hop 2 8 5 (hop 8 9 18 (hop 9 15 21 (.nil 15)))),
  ship 2 32 (hop 2 8 5 (hop 8 14 19 (hop 14 15 30 (.nil 15)))),
  ship 2 6 (hop 2 10 6 (hop 10 14 23 (hop 14 15 30 (.nil 15)))),
  ship 2 8 (hop 2 10 6 (hop 10 9 20 (hop 9 15 21 (.nil 15)))),
  ship 3 13 (hop 2 3 4 (hop 3 4 7 (hop 4 11 11 (hop 11 16 26 (hop 16 17 32 (hop 17 20 35 (.nil 20))))))),
  ship 3 15 (hop 2 3 4 (hop 3 4 7 (hop 4 11 11 (hop 11 16 26 (hop 16 19 33 (hop 19 20 37 (.nil 20))))))),
  ship 3 27 (hop 2 3 4 (hop 3 5 8 (hop 5 16 13 (hop 16 19 33 (hop 19 20 37 (.nil 20)))))),
  ship 3 3 (hop 2 1 2 (hop 1 5 3 (hop 5 16 13 (hop 16 17 32 (hop 17 20 35 (.nil 20)))))),
  ship 4 13 (hop 0 3 1 (hop 3 5 8 (hop 5 9 12 (hop 9 15 21 (hop 15 17 31 (hop 17 18 34 (.nil 18))))))),
  ship 4 15 (hop 0 1 0 (hop 1 5 3 (hop 5 9 12 (hop 9 15 21 (hop 15 17 31 (hop 17 18 34 (.nil 18))))))),
  ship 4 27 (hop 0 1 0 (hop 1 5 3 (hop 5 16 13 (hop 16 17 32 (hop 17 18 34 (.nil 18)))))),
  ship 4 3 (hop 0 3 1 (hop 3 5 8 (hop 5 16 13 (hop 16 19 33 (hop 19 18 36 (.nil 18)))))),
  ship 5 11 (hop 0 3 1 (hop 3 4 7 (hop 4 7 10 (hop 7 8 16 (hop 8 14 19 (.nil 14)))))),
  ship 5 12 (hop 0 3 1 (hop 3 5 8 (hop 5 9 12 (hop 9 10 20 (hop 10 14 23 (.nil 14)))))),
  ship 5 14 (hop 0 3 1 (hop 3 4 7 (hop 4 6 9 (hop 6 10 14 (hop 10 14 23 (.nil 14)))))),
  ship 5 16 (hop 0 1 0 (hop 1 2 2 (hop 2 8 5 (hop 8 14 19 (.nil 14))))),
  ship 5 5 (hop 0 3 1 (hop 3 2 4 (hop 2 10 6 (hop 10 14 23 (.nil 14))))),
  ship 6 11 (hop 6 12 15 (hop 12 13 27 (hop 13 15 29 (hop 15 17 31 (hop 17 20 35 (.nil 20)))))),
  ship 6 12 (hop 6 10 14 (hop 10 11 22 (hop 11 16 26 (hop 16 17 32 (hop 17 20 35 (.nil 20)))))),
  ship 6 14 (hop 6 10 14 (hop 10 14 23 (hop 14 15 30 (hop 15 17 31 (hop 17 20 35 (.nil 20)))))),
  ship 6 16 (hop 6 12 15 (hop 12 18 28 (hop 18 19 36 (hop 19 20 37 (.nil 20))))),
  ship 6 5 (hop 6 10 14 (hop 10 18 24 (hop 18 17 34 (hop 17 20 35 (.nil 20))))),
  ship 7 1 (hop 7 8 16 (hop 8 14 19 (hop 14 10 23 (hop 10 18 24 (hop 18 19 36 (.nil 19)))))),
  ship 7 2 (hop 7 13 17 (hop 13 15 29 (hop 15 17 31 (hop 17 20 35 (hop 20 19 37 (.nil 19)))))),
  ship 7 40 (hop 7 8 16 (hop 8 9 18 (hop 9 10 20 (hop 10 18 24 (hop 18 19 36 (.nil 19)))))),
  ship 7 7 (hop 7 4 10 (hop 4 11 11 (hop 11 16 26 (hop 16 19 33 (.nil 19))))),
  ship 7 8 (hop 7 13 17 (hop 13 12 27 (hop 12 11 25 (hop 11 16 26 (hop 16 19 33 (.nil 19)))))),
  ship 8 1 (hop 1 2 2 (hop 2 10 6 (hop 10 6 14 (hop 6 12 15 (hop 12 13 27 (.nil 13)))))),
  ship 8 2 (hop 1 0 0 (hop 0 3 1 (hop 3 4 7 (hop 4 7 10 (hop 7 13 17 (.nil 13)))))),
  ship 8 40 (hop 1 2 2 (hop 2 10 6 (hop 10 11 22 (hop 11 12 25 (hop 12 13 27 (.nil 13)))))),
  ship 8 7 (hop 1 5 3 (hop 5 9 12 (hop 9 15 21 (hop 15 13 29 (.nil 13))))),
  ship 8 8 (hop 1 5 3 (hop 5 9 12 (hop 9 8 18 (hop 8 7 16 (hop 7 13 17 (.nil 13))))))
]

def Walk.vertices {a b : V} {c : Nat} : Walk a b c → List V
  | .nil v => [v]
  | @Walk.step u _ _ _ _ _ p => u :: p.vertices

theorem packingPaths :
    packing.length = 40 ∧ ∀ p ∈ packing,
      0 < p.mass ∧ p.walk.vertices.Nodup ∧ p.cost = dist p.k := by decide

theorem packingService : ∀ k : K,
    tally packing (fun p => single p.k k * p.mass) = 58 := by decide

theorem packingLoad : ∀ e : E,
    tally packing (fun p => p.walk.uses e * p.mass) = 60 := by decide

namespace Amounts

variable {W : Type} (L : Amounts W)

def allocation (u : W) : List (Shipment W) :=
  packing.map fun p => ⟨p.k, L.copies p.mass u, p.cost, p.walk⟩

theorem allocatedService (u : W) (k : K) :
    L.served (L.allocation u) k = L.copies 58 u := by
  simp only [served, allocation, total_map, copies_mul, copies_sum]
  rw [← packingService k]
  rfl

theorem allocatedLoad (u : W) (e : E) :
    L.used (L.allocation u) e = L.copies 60 u := by
  simp only [used, allocation, total_map, copies_mul, copies_sum]
  rw [← packingLoad e]
  rfl

theorem allocationFeasible (u : W) :
    L.Feasible (L.allocation u) (L.copies 58 u) (L.copies 60 u) := by
  constructor
  · intro k
    rw [allocatedService]
    exact L.refl _
  · intro e
    rw [allocatedLoad]
    exact L.refl _

/-- When the edge capacity is 60u, the largest common service is 58u. -/
theorem exactRouting (hu : L.Unperforated) (u : W) :
    L.Feasible (L.allocation u) (L.copies 58 u) (L.copies 60 u) ∧
    ∀ ps rate, L.Feasible ps rate (L.copies 60 u) → L.le rate (L.copies 58 u) := by
  refine ⟨L.allocationFeasible u, ?_⟩
  intro ps rate h
  apply hu 60 _ _ (by decide)
  have hb := L.routingBound ps _ _ h
  rw [copies_mul] at hb ⊢
  exact hb

theorem ratioAttained (u : W) :
    L.Feasible (L.allocation u) (L.copies 29 (L.copies 2 u)) (L.copies 30 (L.copies 2 u)) := by
  rw [copies_mul, copies_mul]
  exact L.allocationFeasible u

/-- For every capacity divisible by sixty, the attained maximum has ratio 29/30. -/
theorem optimum (hu : L.Unperforated) (cap : W) (hd : ∃ u, L.copies 60 u = cap) :
    ∃ rate ps, L.Feasible ps rate cap ∧ L.copies 30 rate = L.copies 29 cap ∧
      ∀ qs r, L.Feasible qs r cap → L.le r rate := by
  obtain ⟨u, rfl⟩ := hd
  refine ⟨L.copies 58 u, L.allocation u, L.allocationFeasible u, ?_, (L.exactRouting hu u).2⟩
  rw [copies_mul, copies_mul]

end Amounts

end Apex21
