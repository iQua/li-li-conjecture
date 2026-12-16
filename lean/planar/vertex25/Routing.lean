import Distance
import Amounts

/-!
Weak duality with explicit demand and edge accounts. Every traversal of
an undirected edge consumes capacity, independent of the direction.
-/

namespace ThreeFans

namespace Shipment
variable {W : Type} (G : Network)

def valid (p : Shipment W) := G.legal p.k p.tail
def trace (p : Shipment W) := Network.hops (G.demand p.k).src p.tail
end Shipment

namespace Amounts
variable {W : Type} (L : Amounts W)

def served (ps : List (Shipment W)) (i : Nat) :=
  L.total ps fun p => if i = p.k then p.mass else L.z

variable (G : Network)

def used (ps : List (Shipment W)) (k : Port) :=
  L.total ps fun p => L.copies ((p.trace G).count k) p.mass

def feasible (ps : List (Shipment W)) (r unit : W) : Prop :=
  (∀ p ∈ ps, p.valid G = true) ∧
  (∀ i ∈ G.ids, L.le r (L.served ps i)) ∧
  (∀ e ∈ G.links, L.le (L.used G ps (edgeKey e)) (L.copies e.cap unit))

variable (hP : G.PriceChecks)
include hP

theorem revenue (ps : List (Shipment W)) (h : ∀ p ∈ ps, p.valid G = true) :
    L.total G.ids (fun i => L.copies (G.price i) (L.served ps i)) =
    L.total ps (fun p => L.copies (G.price p.k) p.mass) := by
  simp only [served, copies_total]
  rw [swap]
  apply L.total_congr
  intro p hp
  have hi := (G.distance hP p.k p.tail (h p hp)).1
  rw [← L.unique_hit G.ids List.nodup_range p.k hi (L.copies (G.price p.k) p.mass)]
  apply L.total_congr
  intro i _
  by_cases eq : i = p.k
  · simp [eq]
  · simp only [eq, ite_false, copies, total_empty]

theorem charges (ps : List (Shipment W)) (h : ∀ p ∈ ps, p.valid G = true) :
    L.total G.keyList (L.used G ps) =
    L.total ps (fun p => L.copies (p.trace G).length p.mass) := by
  unfold used
  rw [swap]
  apply L.total_congr
  intro p hp
  have ha := (G.distance hP p.k p.tail (h p hp)).2.1
  simp only [← total_hit]
  rw [swap, ← total_const]
  apply L.total_congr
  intro k hk
  simp only [eq_comm (a := k)]
  exact L.unique_hit G.keyList hP.simple k (ha k hk) p.mass

/-- A fractional routing of minimum demand volume r with capacity unit u
satisfies the total demand price times r ≤ the total supply times u. -/
theorem routing_bound (ps : List (Shipment W)) (r u : W) (h : L.feasible G ps r u) :
    L.le (L.copies G.cost r) (L.copies G.slots u) := by
  obtain ⟨hv, hd, he⟩ := h
  have left : L.le (L.copies G.cost r) (L.total ps (fun p => L.copies (G.price p.k) p.mass)) := by
    rw [← hP.request, ← copies_sum, ← L.revenue G hP ps hv]
    apply L.total_le
    intro i hi
    exact L.total_le _ _ _ (fun _ _ => hd i hi)
  have mid : L.le (L.total ps (fun p => L.copies (G.price p.k) p.mass))
      (L.total ps (fun p => L.copies (p.trace G).length p.mass)) := by
    apply L.total_le
    intro p hp
    exact L.copies_mono (G.distance hP p.k p.tail (hv p hp)).2.2 p.mass
  apply L.trans left
  apply L.trans mid
  rw [← L.charges G hP ps hv, Network.keyList, total_map, ← hP.capacity, ← copies_sum]
  exact L.total_le _ _ _ he

end Amounts

end ThreeFans

