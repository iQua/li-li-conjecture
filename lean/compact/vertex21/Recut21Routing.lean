import Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace Recut21Routing
abbrev V := Fin 21
abbrev E := Fin 38
abbrev K := Fin 9

-- Nodes in increasing manuscript height order: Z, 4, 23, 5, 7, 14, v, 8, M, 10, 12, 11, 15, P, 17, u, 18, 2, 13, 20, 21; P is M'.
def edge (e : E) : V × V := (#[(0, 1), (0, 2), (1, 3), (1, 4), (3, 5), (5, 6), (2, 6), (4, 7), (6, 7), (0, 8), (3, 8), (7, 8), (4, 9), (8, 9), (2, 10), (8, 10), (7, 11), (9, 11), (10, 12), (5, 12), (11, 13), (12, 13), (6, 13), (10, 14), (13, 14), (14, 15), (8, 15), (6, 15), (14, 16), (12, 16), (11, 17), (15, 17), (15, 18), (9, 18), (18, 19), (13, 19), (19, 20), (16, 20)])[e.val]!
def dem (k : K) : V × V := (#[(0, 17), (0, 20), (0, 13), (1, 15), (6, 20), (3, 17), (2, 19), (5, 18), (4, 16)])[k.val]!
def price (e : E) : Nat := (#[1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 3, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3, 1, 1, 1, 3, 3, 1, 1, 2, 1, 2, 2, 1, 3, 1, 2])[e.val]!
def dist (k : K) : Nat := (#[7, 8, 6, 7, 7, 7, 7, 7, 5])[k.val]!
def pot (k : K) (v : V) : Nat :=
  ((#[#[0, 1, 2, 2, 3, 3, 3, 4, 3, 4, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 8], #[0, 1, 2, 2, 3, 3, 3, 4, 3, 4, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 8], #[0, 1, 2, 2, 3, 3, 3, 4, 3, 4, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 8], #[1, 0, 3, 1, 2, 2, 4, 3, 4, 3, 5, 4, 4, 5, 6, 7, 5, 6, 5, 6, 7], #[3, 4, 1, 3, 2, 2, 0, 1, 2, 3, 3, 2, 4, 3, 4, 3, 5, 4, 5, 6, 7], #[2, 1, 4, 0, 3, 1, 3, 4, 3, 4, 4, 5, 3, 4, 5, 6, 4, 7, 6, 7, 6], #[2, 3, 0, 4, 3, 3, 1, 2, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 6, 7, 6], #[3, 2, 3, 1, 4, 0, 2, 3, 4, 5, 3, 4, 2, 3, 4, 5, 3, 6, 7, 6, 5], #[3, 2, 3, 3, 0, 4, 2, 1, 2, 1, 3, 2, 4, 3, 4, 5, 5, 4, 3, 4, 5]])[k.val]!)[v.val]!

theorem lip (k : K) (e : E) :
    pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e := by
  exact (by decide : ∀ (k : K) (e : E),
    pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e) k e

theorem boundary (k : K) : pot k (dem k).1 = 0 ∧ pot k (dem k).2 = dist k := by
  exact (by decide : ∀ k : K, pot k (dem k).1 = 0 ∧ pot k (dem k).2 = dist k) k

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

theorem pricesTotal : ((List.finRange 38).map price).sum = 59 := by decide
theorem distancesTotal : ((List.finRange 9).map dist).sum = 61 := by decide

theorem finiteCrossMultiply : 59 * 856 < 61 * 828 := by decide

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

structure Packet where
  k : K
  mass : Nat
  cost : Nat
  walk : Walk (dem k).1 (dem k).2 cost

def edgeUse : List Packet → E → Nat
  | [], _ => 0
  | p :: ps, j => p.mass * p.walk.uses j + edgeUse ps j

def delivered : List Packet → K → Nat
  | [], _ => 0
  | p :: ps, j => p.mass * single p.k j + delivered ps j

theorem totalPaid (ps : List Packet) :
    tally (List.finRange 38) (fun j => price j * edgeUse ps j) =
    tally ps (fun p => p.mass * p.cost) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change tally (List.finRange 38) (fun j => price j *
      (p.mass * p.walk.uses j + edgeUse ps j)) =
      p.mass * p.cost + tally ps (fun p => p.mass * p.cost)
    simp only [Nat.mul_add, tallyAdd, ih]
    have move (j : E) : price j * (p.mass * p.walk.uses j) =
        p.mass * (price j * p.walk.uses j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (price j) p.mass, Nat.mul_assoc]
    simp only [move, tallyMul, wireMass]

theorem totalFloor (ps : List Packet) :
    tally (List.finRange 9) (fun j => dist j * delivered ps j) =
    tally ps (fun p => p.mass * dist p.k) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change tally (List.finRange 9) (fun j => dist j *
      (p.mass * single p.k j + delivered ps j)) =
      p.mass * dist p.k + tally ps (fun p => p.mass * dist p.k)
    simp only [Nat.mul_add, tallyAdd, ih]
    have move (j : K) : dist j * (p.mass * single p.k j) =
        p.mass * (dist j * single p.k j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (dist j) p.mass, Nat.mul_assoc]
    simp only [move, tallyMul, commodityOne]

theorem routing_upper (ps : List Packet) (bits rounds : Nat)
    (common : ∀ k, bits ≤ delivered ps k)
    (caps : ∀ e, edgeUse ps e ≤ rounds) :
    61 * bits ≤ 59 * rounds := by
  have demLe := tallyLe (List.finRange 9)
    (fun j => bits * dist j) (fun j => dist j * delivered ps j)
    (fun j => by
      change bits * dist j ≤ dist j * delivered ps j
      rw [Nat.mul_comm bits]
      exact Nat.mul_le_mul_left _ (common j))
  have pathLe := tallyLe ps (fun p => p.mass * dist p.k) (fun p => p.mass * p.cost)
    (fun p => Nat.mul_le_mul_left _ (pathMinimum p.k p.walk))
  have capLe := tallyLe (List.finRange 38)
    (fun j => price j * edgeUse ps j) (fun j => rounds * price j)
    (fun j => by
      change price j * edgeUse ps j ≤ rounds * price j
      rw [Nat.mul_comm rounds]
      exact Nat.mul_le_mul_left _ (caps j))
  change tally (List.finRange 9) (fun j => bits * dist j) ≤
    tally (List.finRange 9) (fun j => dist j * delivered ps j) at demLe
  rw [tallyMul, totalFloor] at demLe
  unfold tally at demLe
  rw [distancesTotal] at demLe
  rw [tallyMul, totalPaid] at capLe
  unfold tally at pathLe capLe
  rw [pricesTotal] at capLe
  calc
    61 * bits = bits * 61 := Nat.mul_comm _ _
    _ ≤ rounds * 59 := Nat.le_trans demLe (Nat.le_trans pathLe capLe)
    _ = 59 * rounds := Nat.mul_comm _ _

end Recut21Routing

#print axioms Recut21Routing.routing_upper
#print axioms Recut21Routing.finiteCrossMultiply
