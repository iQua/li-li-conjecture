import UnitDistance
import UnitAmounts

/-!
Weak duality with explicit demand and edge accounts. Every traversal of
an undirected edge consumes capacity, independent of the direction.
-/

namespace ThreeFansUnit

namespace Shipment
variable {W : Type} (G : Network)

def valid (p : Shipment W) := G.legal p.k p.tail
def trace (p : Shipment W) := Network.hops (G.demand p.k).src p.tail
def paidTrace (p : Shipment W) := G.paidHops (G.demand p.k).src p.tail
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


omit hP in
private theorem count_filter_of {A : Type} [DecidableEq A] (p : A → Bool) (xs : List A)
    (k : A) (hk : p k = true) : (xs.filter p).count k = xs.count k := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases e : a = k
    · subst a; simp [hk, ih]
    · by_cases h : p a = true
      · simp [h, e, ih]
      · simp [h, e, ih]

theorem charges (ps : List (Shipment W)) (h : ∀ p ∈ ps, p.valid G = true) :
    L.total G.paidKeys (L.used G ps) =
    L.total ps (fun p => L.copies (p.paidTrace G).length p.mass) := by
  unfold used
  rw [swap]
  apply L.total_congr
  intro p hp
  have ha := (G.distance hP p.k p.tail (h p hp)).2.1
  have he : L.total G.paidKeys (fun k => L.copies ((p.trace G).count k) p.mass) =
      L.total G.paidKeys (fun k => L.copies ((p.paidTrace G).count k) p.mass) := by
    apply L.total_congr
    intro k hk
    have paid : G.paid k = true := (List.mem_filter.mp hk).2
    have hh := count_filter_of G.paid (p.trace G) k paid
    simpa [Shipment.paidTrace, Shipment.trace, Network.paidHops] using
      congrArg (fun c => L.copies c p.mass) hh.symm
  rw [he]
  simp only [← total_hit]
  rw [swap, ← total_const]
  apply L.total_congr
  intro k hk
  simp only [eq_comm (a := k)]
  have hh := List.mem_filter.mp hk
  exact L.unique_hit G.paidKeys (hP.simple.filter _) k (List.mem_filter.mpr ⟨ha k hh.1, hh.2⟩) p.mass

/-- A fractional routing of minimum demand volume r with capacity unit u
satisfies the total demand price times r ≤ the total supply times u. -/
theorem routing_bound (ps : List (Shipment W)) (r u : W) (h : L.feasible G ps r u) :
    L.le (L.copies G.cost r) (L.copies G.paidSlots u) := by
  obtain ⟨hv, hd, he⟩ := h
  have left : L.le (L.copies G.cost r) (L.total ps (fun p => L.copies (G.price p.k) p.mass)) := by
    rw [← hP.request, ← copies_sum, ← L.revenue G hP ps hv]
    apply L.total_le
    intro i hi
    exact L.total_le _ _ _ (fun _ _ => hd i hi)
  have mid : L.le (L.total ps (fun p => L.copies (G.price p.k) p.mass))
      (L.total ps (fun p => L.copies (p.paidTrace G).length p.mass)) := by
    apply L.total_le
    intro p hp
    exact L.copies_mono (G.distance hP p.k p.tail (hv p hp)).2.2 p.mass
  apply L.trans left
  apply L.trans mid
  rw [← L.charges G hP ps hv, ← hP.paidCount, ← L.total_const]
  apply L.total_le
  intro k hk
  have hkey : k ∈ G.keyList := (List.mem_filter.mp hk).1
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hkey
  have hun : e.cap = 1 := of_decide_eq_true (List.all_eq_true.mp hP.unit _ hm)
  simpa [hun, L.succ 0, Amounts.copies, Amounts.total, L.right] using he e hm

end Amounts

end ThreeFansUnit
