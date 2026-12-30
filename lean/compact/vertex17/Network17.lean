import Std

namespace Seventeen

abbrev Site := Fin 17
abbrev Link := Fin 33
abbrev Lane := Fin 35
abbrev Session := Fin 9
abbrev Bit := Fin 3

/-- The site order is s1, s3, s2, P13, C, D, m1, m3, m12, m13, V, W, T23, t1, t2, t3, U.
The two endpoints specify a reference direction on each undirected link. -/
def edge (e : Link) : Site × Site :=
  (#[(0, 6), (0, 2), (0, 3), (1, 7), (1, 3), (2, 8),
    (2, 4), (3, 9), (3, 4), (4, 5), (4, 10), (5, 6),
    (5, 7), (5, 11), (6, 8), (6, 9), (6, 12), (7, 9),
    (7, 13), (8, 10), (8, 15), (9, 10), (9, 14), (9, 16),
    (10, 11), (10, 16), (11, 12), (11, 13), (12, 14), (12, 15),
    (13, 14), (14, 16), (15, 16)] : Array (Site × Site))[e.val]'e.isLt

/-- Sessions are indexed independently, including repeated endpoint pairs. -/
def demand (k : Session) : Site × Site :=
  (#[(0, 13), (2, 14), (1, 15), (0, 16), (0, 16),
    (1, 16), (5, 16), (5, 16), (6, 16)] : Array (Site × Site))[k.val]'k.isLt

def tick (v : Site) : Nat :=
  (#[0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7, 8, 8, 9, 9, 10] : Array Nat)[v.val]'v.isLt

/-- A lane can carry one symbol in one direction each round. -/
def link (w : Lane) : Link :=
  (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 25, 31] : Array Link)[w.val]'w.isLt

def capacity (e : Link) : Nat :=
  if e = 25 ∨ e = 31 then 2 else 1

def tail (w : Lane) : Site := (edge (link w)).1
def head (w : Lane) : Site := (edge (link w)).2

def GraphInventory : Prop :=
    ((List.finRange 33).map edge).Nodup ∧
    (∀ e, (edge e).1 < (edge e).2) ∧
    (∀ v, (List.finRange 33).any (fun e => (edge e).1 == v || (edge e).2 == v) = true) ∧
    ((List.finRange 9).map demand).eraseDups.length = 7 ∧
    (∀ k, (demand k).1 ≠ (demand k).2) ∧
    ((List.finRange 33).filter (fun e => capacity e == 2)).map edge =
      [(10,16),(14,16)] ∧
    (∀ e, capacity e = 1 ∨ capacity e = 2) ∧
    (∀ e, ((List.finRange 35).filter (fun w => link w == e)).length = capacity e)

theorem inventory : GraphInventory := by
  unfold GraphInventory
  decide

theorem timing : ∀ w, tick (tail w) < tick (head w) ∧ tick (tail w) ≤ 9 := by
  decide

theorem channel_count (e : Link) :
    ((List.finRange 35).filter (fun w => link w == e)).length = capacity e :=
  inventory.2.2.2.2.2.2.2 e

namespace Subdivision

def left (i : Fin 3) : Site := (#[9,14,15] : Array Site)[i.val]'i.isLt
def right (i : Fin 3) : Site := (#[3,12,16] : Array Site)[i.val]'i.isLt

def inside (i j : Fin 3) : List Site :=
  if i = 0 ∧ j = 1 then [6]
  else if i = 1 ∧ j = 0 then [13,7,1]
  else if i = 2 ∧ j = 0 then [8,2,0]
  else []

def adjacent (a b : Site) : Bool :=
  (List.finRange 33).any fun e => edge e == (a,b) || edge e == (b,a)

def follows : Site → List Site → Site → Bool
  | a, [], b => adjacent a b
  | a, v :: vs, b => adjacent a v && follows v vs b

/-- The six branch vertices and all internal path vertices are distinct. -/
def IsK33 : Prop :=
  ((List.finRange 3).map left ++ (List.finRange 3).map right ++
    (List.finRange 3).flatMap (fun i => (List.finRange 3).flatMap (inside i))).Nodup ∧
  (∀ i j, follows (left i) (inside i j) (right j) = true)

theorem k33_subdivision : IsK33 := by
  unfold IsK33
  decide

end Subdivision

end Seventeen
