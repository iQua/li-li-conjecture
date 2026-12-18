import Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace SixRouting
abbrev V := Fin 24
abbrev E := Fin 44
abbrev K := Fin 3
def names : Array String := #["S", "T", "a", "a'", "b", "b'", "c", "c'", "g", "g'", "h", "i", "i'", "o", "q", "q'", "s", "s'", "x", "x'", "y", "y'", "z", "z'"]
def edge (e : E) : V × V := (#[(0, 14), (0, 15), (1, 18), (1, 19), (2, 18), (2, 22), (3, 19), (3, 23), (4, 11), (4, 18), (4, 20), (4, 22), (5, 12), (5, 19), (5, 21), (5, 23), (6, 13), (6, 18), (6, 20), (6, 22), (7, 13), (7, 19), (7, 21), (7, 23), (8, 11), (8, 14), (8, 20), (8, 22), (9, 12), (9, 15), (9, 21), (9, 23), (10, 14), (10, 15), (10, 20), (10, 21), (13, 16), (13, 17), (14, 16), (15, 17), (16, 20), (16, 22), (17, 21), (17, 23)])[e.val]!
def dem (k : K) : V × V := (#[(11, 3), (2, 12), (0, 1)])[k.val]!
def price (e : E) : Nat := (#[1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])[e.val]!
def cap (e : E) : Nat := (#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 2, 3, 1, 2, 2, 3, 1, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])[e.val]!
def terminals : List V := [11,3,2,12,0,1]
theorem six_distinct_terminals : terminals.Nodup ∧
  terminals = (List.finRange 3).flatMap (fun k => [(dem k).1,(dem k).2]) := by decide
theorem simple_graph : (List.finRange 44 |>.map edge).Nodup ∧
  (∀ e : E, (edge e).1.val < (edge e).2.val) := by decide
theorem all_vertices_used (v : V) : ∃ e : E, v = (edge e).1 ∨ v = (edge e).2 := by
  have h := (by decide : ∀ x : V, (List.finRange 44).any
    (fun e => decide (x = (edge e).1 ∨ x = (edge e).2)) = true) v
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
  exact ⟨e, of_decide_eq_true he⟩
theorem caps_positive_max_three : (∀ e : E, 1 ≤ cap e ∧ cap e ≤ 3) ∧ (∃ e : E, cap e = 3) := by
  refine ⟨by decide, ?_⟩
  have h : (List.finRange 44).any (fun e : E => decide (cap e = 3)) = true := by decide
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
  exact ⟨e, of_decide_eq_true he⟩
theorem price_capacity : ((List.finRange 44).map (fun e => price e * cap e)).sum = 82 := by decide
def pot (k : K) (v : V) : Nat := ((#[#[3, 4, 3, 7, 1, 5, 3, 5, 1, 5, 3, 0, 6, 4, 2, 4, 3, 5, 2, 6, 2, 4, 2, 6], #[4, 3, 0, 6, 2, 6, 2, 4, 2, 6, 4, 3, 7, 3, 3, 5, 2, 4, 1, 5, 3, 5, 1, 5], #[0, 7, 4, 4, 4, 4, 4, 4, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 5, 5, 3, 3, 3, 3]])[k.val]!)[v.val]!
theorem lip (k : K) (e : E) :
  pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
  pot k (edge e).1 ≤ pot k (edge e).2 + price e :=
  (by decide : ∀ (k : K) (e : E), pot k (edge e).2 ≤ pot k (edge e).1 + price e ∧
    pot k (edge e).1 ≤ pot k (edge e).2 + price e) k e
theorem boundary (k : K) : pot k (dem k).1 = 0 ∧ pot k (dem k).2 = 7 :=
  (by decide : ∀ k : K, pot k (dem k).1 = 0 ∧ pot k (dem k).2 = 7) k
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
    7 ≤ c := by
  simpa [(boundary k).1, (boundary k).2] using walkPotential k p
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
    tally (List.finRange 44) (fun j => price j * single e j) = price e :=
  (by decide : ∀ e : E,
    tally (List.finRange 44) (fun j => price j * single e j) = price e) e
theorem commodityOne (k : K) :
    tally (List.finRange 3) (fun j => 7 * single k j) = 7 :=
  (by decide : ∀ k : K,
    tally (List.finRange 3) (fun j => 7 * single k j) = 7) k
theorem wireMass {a b : V} {c : Nat} (p : Walk a b c) :
    tally (List.finRange 44) (fun j => price j * p.uses j) = c := by
  induction p with
  | nil a =>
    change tally (List.finRange 44) (fun j => price j * 0) = 0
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
    tally (List.finRange 44) (fun j => price j * edgeUse ps j) =
    tally ps (fun p => p.mass * p.cost) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change tally (List.finRange 44) (fun j => price j *
      (p.mass * p.walk.uses j + edgeUse ps j)) =
      p.mass * p.cost + tally ps (fun p => p.mass * p.cost)
    simp only [Nat.mul_add, tallyAdd, ih]
    have move (j : E) : price j * (p.mass * p.walk.uses j) =
        p.mass * (price j * p.walk.uses j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (price j) p.mass, Nat.mul_assoc]
    simp only [move, tallyMul, wireMass]
theorem totalFloor (ps : List Packet) :
    tally (List.finRange 3) (fun j => 7 * delivered ps j) =
    tally ps (fun p => p.mass * 7) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    change tally (List.finRange 3) (fun j => 7 *
      (p.mass * single p.k j + delivered ps j)) =
      p.mass * 7 + tally ps (fun p => p.mass * 7)
    simp only [Nat.mul_add, tallyAdd, ih]
    have move (j : K) : 7 * (p.mass * single p.k j) =
        p.mass * (7 * single p.k j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 7 p.mass, Nat.mul_assoc]
    rw [show (fun j => 7 * (p.mass * single p.k j)) =
        (fun j => p.mass * (7 * single p.k j)) from funext move]
    rw [tallyMul, commodityOne]
theorem routing_upper (ps : List Packet) (bits rounds : Nat)
    (common : ∀ k, bits ≤ delivered ps k)
    (caps : ∀ e, edgeUse ps e ≤ rounds * cap e) :
    21 * bits ≤ 82 * rounds := by
  have demLe := tallyLe (List.finRange 3)
    (fun _ => bits * 7) (fun j => 7 * delivered ps j)
    (fun j => by
      change bits * 7 ≤ 7 * delivered ps j
      rw [Nat.mul_comm bits]
      exact Nat.mul_le_mul_left _ (common j))
  have pathLe := tallyLe ps (fun p => p.mass * 7) (fun p => p.mass * p.cost)
    (fun p => Nat.mul_le_mul_left _ (pathMinimum p.k p.walk))
  have capLe := tallyLe (List.finRange 44)
    (fun j => price j * edgeUse ps j) (fun j => rounds * (price j * cap j))
    (fun j => by
      change price j * edgeUse ps j ≤ rounds * (price j * cap j)
      have h := Nat.mul_le_mul_left (price j) (caps j)
      simpa only [← Nat.mul_assoc, Nat.mul_comm (price j) rounds] using h)
  rw [tallyMul, totalFloor] at demLe
  rw [tallyMul, totalPaid] at capLe
  unfold tally at capLe
  rw [price_capacity] at capLe
  have hd : tally (List.finRange 3) (fun _ => 7) = 21 := by decide
  rw [hd] at demLe
  have hc : tally ps (fun p => p.mass * p.cost) ≤ rounds * 82 := capLe
  calc
    21 * bits = bits * 21 := Nat.mul_comm _ _
    _ ≤ rounds * 82 := Nat.le_trans demLe (Nat.le_trans pathLe hc)
    _ = 82 * rounds := Nat.mul_comm _ _
end SixRouting
#print axioms SixRouting.routing_upper
#print axioms SixRouting.six_distinct_terminals

