import Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace Routing15
abbrev V := Fin 15
abbrev E := Fin 34
abbrev K := Fin 11

def edge (e : E) : V × V := (#[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (10, 14), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14)])[e.val]!
def dem (k : K) : V × V := (#[(0, 14), (0, 11), (1, 12), (2, 13), (3, 14), (0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14)])[k.val]!
/-- price 1 on edges of step 1 and 2 on edges of steps 4 and 6 -/
def price (e : E) : Nat := (#[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])[e.val]!
def dist (k : K) : Nat := (#[6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5])[k.val]!
/-- pot k v is the priced distance from the source of demand k to v -/
def pot (k : K) (v : V) : Nat :=
  ((#[#[0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 6], #[0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 6], #[1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5], #[2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4], #[3, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5], #[0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 6], #[1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5], #[2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4], #[3, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5], #[2, 3, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 4], #[3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5]])[k.val]!)[v.val]!

theorem lip (k : K) (e : E) :
    pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e := by
  exact (by decide : ∀ (k : K) (e : E),
    pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e) k e

theorem boundary (k : K) : pot k (dem k).1 = 0 ∧ pot k (dem k).2 = dist k := by
  exact (by decide : ∀ k : K, pot k (dem k).1 = 0 ∧ pot k (dem k).2 = dist k) k

/-- An undirected walk from a to b of total price c. -/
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

theorem pricesTotal : ((List.finRange 34).map price).sum = 54 := by decide
theorem distancesTotal : ((List.finRange 11).map dist).sum = 56 := by decide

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

theorem tallyMul (xs : List α) (m : Nat) (f : α → Nat) :
    tally xs (fun a => m * f a) = m * tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    change m * f a + tally xs (fun a => m * f a) = m * (f a + tally xs f)
    rw [ih, Nat.mul_add]

theorem tallyLe (xs : List α) (f g : α → Nat) (h : ∀ a, f a ≤ g a) :
    tally xs f ≤ tally xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    change f a + tally xs f ≤ g a + tally xs g
    exact Nat.add_le_add (h a) ih

def single {n : Nat} (i j : Fin n) : Nat := if i = j then 1 else 0

def Walk.uses {a b : V} {c : Nat} (j : E) : Walk a b c → Nat
  | .nil _ => 0
  | .step e _ p => single e j + p.uses j

theorem wireOne (e : E) :
    tally (List.finRange 34) (fun j => price j * single e j) = price e := by
  exact (by decide : ∀ e : E,
    tally (List.finRange 34) (fun j => price j * single e j) = price e) e

theorem commodityOne (k : K) :
    tally (List.finRange 11) (fun j => dist j * single k j) = dist k := by
  exact (by decide : ∀ k : K,
    tally (List.finRange 11) (fun j => dist j * single k j) = dist k) k

theorem wireMass {a b : V} {c : Nat} (p : Walk a b c) :
    tally (List.finRange 34) (fun j => price j * p.uses j) = c := by
  induction p with
  | nil a =>
    change tally (List.finRange 34) (fun j => price j * 0) = 0
    decide
  | @step a v b c e h p ih =>
    simp only [Walk.uses, Nat.mul_add, tallyAdd, wireOne, ih]

/-- A routing is a list of packets: an integer mass on a walk serving demand k. -/
structure Packet where
  k : K
  mass : Nat
  cost : Nat
  walk : Walk (dem k).1 (dem k).2 cost

/-- total mass crossing edge j, both directions together -/
def edgeUse : List Packet → E → Nat
  | [], _ => 0
  | p :: ps, j => p.mass * p.walk.uses j + edgeUse ps j

def delivered : List Packet → K → Nat
  | [], _ => 0
  | p :: ps, j => p.mass * single p.k j + delivered ps j

theorem totalPaid (ps : List Packet) :
    tally (List.finRange 34) (fun j => price j * edgeUse ps j) =
    tally ps (fun p => p.mass * p.cost) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change tally (List.finRange 34) (fun j => price j *
      (p.mass * p.walk.uses j + edgeUse ps j)) =
      p.mass * p.cost + tally ps (fun p => p.mass * p.cost)
    simp only [Nat.mul_add, tallyAdd, ih]
    have move (j : E) : price j * (p.mass * p.walk.uses j) =
        p.mass * (price j * p.walk.uses j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (price j) p.mass, Nat.mul_assoc]
    simp only [move, tallyMul, wireMass]

theorem totalFloor (ps : List Packet) :
    tally (List.finRange 11) (fun j => dist j * delivered ps j) =
    tally ps (fun p => p.mass * dist p.k) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change tally (List.finRange 11) (fun j => dist j *
      (p.mass * single p.k j + delivered ps j)) =
      p.mass * dist p.k + tally ps (fun p => p.mass * dist p.k)
    simp only [Nat.mul_add, tallyAdd, ih]
    have move (j : K) : dist j * (p.mass * single p.k j) =
        p.mass * (dist j * single p.k j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (dist j) p.mass, Nat.mul_assoc]
    simp only [move, tallyMul, commodityOne]

/-- If every demand receives at least `bits` and every edge carries at most
`rounds` in its two directions together, then 56 bits ≤ 54 rounds, that is,
common rate at most 27/28. -/
theorem routing_upper (ps : List Packet) (bits rounds : Nat)
    (common : ∀ k, bits ≤ delivered ps k)
    (caps : ∀ e, edgeUse ps e ≤ rounds) :
    56 * bits ≤ 54 * rounds := by
  have demLe := tallyLe (List.finRange 11)
    (fun j => bits * dist j) (fun j => dist j * delivered ps j)
    (fun j => by
      change bits * dist j ≤ dist j * delivered ps j
      rw [Nat.mul_comm bits]
      exact Nat.mul_le_mul_left _ (common j))
  have pathLe := tallyLe ps (fun p => p.mass * dist p.k) (fun p => p.mass * p.cost)
    (fun p => Nat.mul_le_mul_left _ (pathMinimum p.k p.walk))
  have capLe := tallyLe (List.finRange 34)
    (fun j => price j * edgeUse ps j) (fun j => rounds * price j)
    (fun j => by
      change price j * edgeUse ps j ≤ rounds * price j
      rw [Nat.mul_comm rounds]
      exact Nat.mul_le_mul_left _ (caps j))
  change tally (List.finRange 11) (fun j => bits * dist j) ≤
    tally (List.finRange 11) (fun j => dist j * delivered ps j) at demLe
  rw [tallyMul, totalFloor] at demLe
  unfold tally at demLe
  rw [distancesTotal] at demLe
  rw [tallyMul, totalPaid] at capLe
  unfold tally at pathLe capLe
  rw [pricesTotal] at capLe
  calc
    56 * bits = bits * 56 := Nat.mul_comm _ _
    _ ≤ rounds * 54 := Nat.le_trans demLe (Nat.le_trans pathLe capLe)
    _ = 54 * rounds := Nat.mul_comm _ _

end Routing15

#print axioms Routing15.routing_upper
