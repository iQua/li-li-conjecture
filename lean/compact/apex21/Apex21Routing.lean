import Apex21Graph
import Apex21Amounts

namespace Apex21

def price (e : E) : Nat :=
  (#[1, 1, 1, 2, 1, 3, 3, 1, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1,
    1, 1, 2, 1, 1, 3, 1, 1, 1, 3, 2, 2, 1, 2, 2, 1, 1, 1, 1])[e.val]'e.isLt

def dist (k : K) : Nat :=
  (#[6, 6, 6, 8, 8, 6, 6, 7, 7])[k.val]'k.isLt

/-- One potential per commodity, based at its source. -/
def pot (k : K) (v : V) : Nat :=
  let row : Vector Nat 21 :=
    (#[#v[2, 3, 2, 1, 0, 3, 2, 2, 3, 4, 3, 2, 3, 4, 4, 6, 3, 5, 6, 5, 6],
    #v[2, 3, 2, 1, 0, 3, 2, 2, 3, 4, 3, 2, 3, 4, 4, 6, 3, 5, 6, 5, 6],
    #v[2, 1, 0, 1, 2, 3, 4, 4, 3, 4, 3, 4, 5, 6, 4, 6, 5, 7, 6, 7, 8],
    #v[2, 1, 0, 1, 2, 3, 4, 4, 3, 4, 3, 4, 5, 6, 4, 6, 5, 7, 6, 7, 8],
    #v[0, 1, 2, 1, 2, 3, 4, 4, 5, 4, 5, 4, 5, 6, 6, 6, 5, 7, 8, 7, 8],
    #v[0, 1, 2, 1, 2, 3, 4, 4, 5, 4, 5, 4, 5, 6, 6, 6, 5, 7, 8, 7, 8],
    #v[4, 5, 4, 3, 2, 3, 0, 4, 3, 2, 1, 2, 1, 2, 2, 4, 3, 5, 4, 5, 6],
    #v[4, 5, 4, 3, 2, 3, 4, 0, 1, 2, 3, 4, 3, 2, 2, 4, 5, 5, 6, 7, 6],
    #v[1, 0, 1, 2, 3, 2, 5, 5, 4, 3, 4, 5, 6, 7, 5, 5, 4, 6, 7, 6, 7]])[k.val]'k.isLt
  row[v.val]'v.isLt

theorem lip (k : K) (e : E) :
    pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e := by
  exact (by decide : ∀ (k : K) (e : E),
    pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e) k e

theorem boundary (k : K) : pot k (dem k).1 = 0 ∧ pot k (dem k).2 = dist k := by
  exact (by decide : ∀ k : K, pot k (dem k).1 = 0 ∧ pot k (dem k).2 = dist k) k

/-- A walk can traverse either direction of a physical edge, repeatedly if needed.
    Its type tracks both ends and the sum of edge prices. -/
inductive Walk : V → V → Nat → Type where
  | nil (a : V) : Walk a a 0
  | step {a v b : V} {c : Nat} (e : E)
      (h : edge e = (a,v) ∨ edge e = (v,a))
      (tail : Walk v b c) : Walk a b (price e + c)

theorem walkPotential (k : K) {a b : V} {c : Nat} (p : Walk a b c) :
    pot k b ≤ pot k a + c := by
  induction p with
  | nil a => simp
  | @step a v b c e h tail ih =>
    have he : pot k v ≤ pot k a + price e := by
      rcases h with hf | hr
      · simpa [hf] using (lip k e).1
      · simpa [hr] using (lip k e).2
    omega

theorem pathMinimum (k : K) {c : Nat} (p : Walk (dem k).1 (dem k).2 c) :
    dist k ≤ c := by
  simpa [(boundary k).1, (boundary k).2] using walkPotential k p

theorem pricesTotal : ((List.finRange 38).map price).sum = 58 := by decide
theorem distancesTotal : ((List.finRange 9).map dist).sum = 60 := by decide

def tally (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem tallyAdd (xs : List α) (f g : α → Nat) :
    tally xs (fun a => f a + g a) = tally xs f + tally xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + g a + tally xs (fun a => f a + g a) =
      (f a + tally xs f) + (g a + tally xs g)
    rw [ih]
    omega

def single {n : Nat} (i j : Fin n) : Nat := if i = j then 1 else 0

def Walk.uses {a b : V} {c : Nat} (j : E) : Walk a b c → Nat
  | .nil _ => 0
  | .step e _ p => single e j + p.uses j

theorem wireOne (e : E) :
    tally (List.finRange 38) (fun j => price j * single e j) = price e := by
  exact (by decide : ∀ e : E,
    tally (List.finRange 38) (fun j => price j * single e j) = price e) e

theorem commodityOne (k : K) :
    tally (List.finRange 9) (fun j => dist j * single k j) = dist k := by
  exact (by decide : ∀ k : K,
    tally (List.finRange 9) (fun j => dist j * single k j) = dist k) k

theorem wireMass {a b : V} {c : Nat} (p : Walk a b c) :
    tally (List.finRange 38) (fun j => price j * p.uses j) = c := by
  induction p with
  | nil a =>
    change tally (List.finRange 38) (fun j => price j * 0) = 0
    decide
  | @step a v b c e h p ih =>
    simp only [Walk.uses, Nat.mul_add, tallyAdd, wireOne, ih]

structure Shipment (W : Type) where
  k : K
  mass : W
  cost : Nat
  walk : Walk (dem k).1 (dem k).2 cost

namespace Amounts

variable {W : Type} (L : Amounts W)

def served (ps : List (Shipment W)) (j : K) : W :=
  L.total ps (fun p => L.copies (single p.k j) p.mass)

/-- Both directions and all occurrences count against one shared edge budget. -/
def used (ps : List (Shipment W)) (e : E) : W :=
  L.total ps (fun p => L.copies (p.walk.uses e) p.mass)

def Feasible (ps : List (Shipment W)) (rate cap : W) : Prop :=
  (∀ k, L.le rate (L.served ps k)) ∧ (∀ e, L.le (L.used ps e) cap)

theorem serviceValue (ps : List (Shipment W)) :
    L.total (List.finRange 9) (fun j => L.copies (dist j) (L.served ps j)) =
    L.total ps (fun p => L.copies (dist p.k) p.mass) := by
  simp only [served, copies_total]
  rw [swap]
  apply L.total_congr
  intro p _
  simp only [copies_mul, copies_sum]
  have h := commodityOne p.k
  unfold tally at h
  rw [h]

theorem edgeValue (ps : List (Shipment W)) :
    L.total (List.finRange 38) (fun j => L.copies (price j) (L.used ps j)) =
    L.total ps (fun p => L.copies p.cost p.mass) := by
  simp only [used, copies_total]
  rw [swap]
  apply L.total_congr
  intro p _
  simp only [copies_mul, copies_sum]
  have h := wireMass p.walk
  unfold tally at h
  rw [h]

/-- Weak duality for arbitrary finite families of nonnegative path weights. -/
theorem routingBound (ps : List (Shipment W)) (rate cap : W)
    (h : L.Feasible ps rate cap) : L.le (L.copies 60 rate) (L.copies 58 cap) := by
  have a : L.le (L.copies 60 rate) (L.total ps (fun p => L.copies (dist p.k) p.mass)) := by
    rw [← distancesTotal, ← copies_sum, ← L.serviceValue ps]
    apply L.total_le
    exact fun j _ => L.repeat_le _ (h.1 j)
  have b : L.le (L.total ps (fun p => L.copies (dist p.k) p.mass))
      (L.total ps (fun p => L.copies p.cost p.mass)) := by
    apply L.total_le
    exact fun p _ => L.copies_mono (pathMinimum p.k p.walk) p.mass
  have c : L.le (L.total ps (fun p => L.copies p.cost p.mass)) (L.copies 58 cap) := by
    rw [← L.edgeValue ps, ← pricesTotal, ← copies_sum]
    apply L.total_le
    exact fun j _ => L.repeat_le _ (h.2 j)
  exact L.trans a (L.trans b c)

theorem ratioUpper (hu : L.Unperforated) (ps : List (Shipment W)) (rate cap : W)
    (h : L.Feasible ps rate cap) : L.le (L.copies 30 rate) (L.copies 29 cap) := by
  apply hu 2 _ _ (by decide)
  rw [copies_mul, copies_mul]
  exact L.routingBound ps rate cap h

theorem noMatchingRoute (u : W) (hu : L.Positive u) (ps : List (Shipment W)) :
    ¬ L.Feasible ps (L.copies 930 u) (L.copies 962 u) := by
  intro h
  have hb := L.routingBound ps _ _ h
  rw [copies_mul, copies_mul] at hb
  exact (by decide : ¬ 60 * 930 ≤ 58 * 962) (hu _ _ hb)

end Amounts

end Apex21
