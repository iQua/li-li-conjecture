import NineSites.Coord

set_option autoImplicit false

/-!
# Inserting inequalities in a flexible order

Core Lean only. A ray carries its zero set, 37 coordinates and its values on the rows still to be
inserted. The next row is always moved to the last column. The coordinates and the order of
insertion are only suggestions, the correctness proof does not use them.
-/
namespace NineSites.Topo

structure R where
  z : Mask
  y : Array Int
deriving Inhabited

/-- Euclid's algorithm on small numbers. The library function always calls a bignum routine. -/
def euclid (a b : Nat) : Nat := if h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

def gcdFrom (a : Array Int) : Nat → Nat → Nat
  | 0, g => g
  | i + 1, g => if g = 1 then 1 else gcdFrom a i (euclid (a.getD i 0).natAbs g)

/-- A positive multiple of `k a + h b`. -/
def join (h k : Int) (a b : Array Int) : Array Int :=
  let c := Array.zipWith (fun x y => k * x + h * y) a b
  let g := gcdFrom c c.size 0
  if g ≤ 1 then c else c.map (· / (g : Int))

structure Split where
  pos : List (Int × R)
  neg : List (Int × R)
  zero : List R

/-- Sort the rays by the sign in the last column, remove this column. -/
def split (r : Nat) : List R → Split → Split
  | [], s => s
  | ⟨z, y⟩ :: l, ⟨p, q, o⟩ =>
    let h := y.getD (y.size - 1) 0
    let y := y.pop
    if 0 < h then split r l ⟨(h, ⟨z, y⟩) :: p, q, o⟩
    else if h < 0 then split r l ⟨p, (-h, ⟨z, y⟩) :: q, o⟩
    else split r l ⟨p, q, ⟨z.set r, y⟩ :: o⟩

def meetOne (d r : Nat) (zs : List Mask) (h : Int) (a : R) : List (Int × R) → List R → List R
  | [], acc => acc
  | (k, b) :: l, acc =>
    if (a.z.inter b.z).count + 2 < d then meetOne d r zs h a l acc
    else
      let com := a.z.inter b.z
      if zs.any (third com a.z b.z) then meetOne d r zs h a l acc
      else meetOne d r zs h a l (⟨com.set r, join h k a.y b.y⟩ :: acc)

/-- The zero sets that share at least `c` rows with `a`, those with many common rows first. -/
def nearest (c : Nat) (a : Mask) : List Mask → List Mask → List Mask → List Mask → List Mask
  | [], x, y, w => x ++ (y ++ w)
  | z :: l, x, y, w =>
    let n := (a.inter z).count
    if n < c then nearest c a l x y w
    else if c + 5 < n then nearest c a l (z :: x) y w
    else if c + 2 < n then nearest c a l x (z :: y) w
    else nearest c a l x y (z :: w)

/-- With many negative rays the possible obstructions for `a` are selected first. -/
def meetRays (d r : Nat) (wide : Bool) (zs : List Mask) (neg : List (Int × R)) :
    List (Int × R) → List R → List R
  | [], acc => acc
  | (h, a) :: l, acc =>
    let near := if wide then nearest (d - 2) a.z zs [] [] [] else zs
    meetRays d r wide zs neg l (meetOne d r near h a neg (a :: acc))

/-- Signs in column `c`. -/
def signs (c : Nat) : List R → Nat → Nat → Nat × Nat
  | [], p, q => (p, q)
  | v :: l, p, q =>
    let h := v.y.getD c 0
    if 0 < h then signs c l (p + 1) q else if h < 0 then signs c l p (q + 1) else signs c l p q

/-- Suggest the column with the fewest pairs among `37 + i, i < n`. -/
def choose (l : List R) : Nat → Nat → Nat → Nat × Nat
  | 0, best, id => (best, id)
  | i + 1, best, id =>
    if best = 0 then (best, id) else
    let (p, q) := signs (37 + i) l 0 0
    if p * q < best then choose l i (p * q) i else choose l i best id

/-- Insert the rows with labels `ls`. -/
def insertRows (d : Nat) : Nat → Array Nat → List R → Nat → Option (List R)
  | 0, _, l, _ => some l
  | n + 1, ls, l, lim =>
    let (cost, k) := if n = 0 then (0, 0) else choose l (n + 1) (lim + 1) n
    if lim < cost then none else
    let ls := ls.swapIfInBounds k n
    let l := if k = n then l else l.map fun v => ⟨v.z, v.y.swapIfInBounds (37 + k) (37 + n)⟩
    let r := ls.getD n 0
    let zs := l.map (·.z)
    let s := split r l ⟨[], [], []⟩
    insertRows d n ls.pop (meetRays d r (12 < s.neg.length) zs s.neg s.pos s.zero) (lim - cost)

/-- Values of `x` at the rows of a list. -/
def values (x : Array Int) (rest : List (Nat × Row)) : Array Int :=
  rest.foldl (fun a r => a.push (ev x r.2)) x

/-- `x` is positive on row `p` of the list and zero on the others. -/
def isDual (x : Array Int) (p : Nat) : List (Nat × Row) → Mask → Option Mask
  | [], m => some m
  | (q, r) :: l, m =>
    let v := ev x r
    if q = p then (if 0 < v then isDual x p l m else none)
    else if v = 0 then isDual x p l (m.set q) else none

def start (front rest : List (Nat × Row)) :
    List (Nat × Row) → List (Array Int) → Option (List R)
  | [], [] => some []
  | (p, _) :: l, x :: xs =>
    if x.size ≠ 37 then none else
    match isDual x p front ⟨0, 0, 0⟩, start front rest l xs with
    | some z, some t => some (⟨z, values x rest⟩ :: t)
    | _, _ => none
  | _, _ => none

/-- The rays of the cone with rows `front` and `rest`. -/
def cone (front rest : List (Nat × Row)) (duals : List (Array Int)) (lim : Nat) :
    Option (List R) :=
  if ¬(front.map (·.1)).Nodup then none else
  match start front rest front duals with
  | some l => insertRows front.length rest.length (rest.map (·.1)).toArray l lim
  | none => none

end NineSites.Topo
