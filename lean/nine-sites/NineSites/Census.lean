import NineSites.Extract

set_option autoImplicit false

/-!
# Counting the vertices and the extreme rays

Core Lean only. For one listed point `x`, `row x` is a pair of numbers: the size of the orbit of
`x` under relabelings with signs, and the number of points of this orbit that are joined by an edge
to the cut with all signs equal. The sums of these numbers over the list are the number of vertices
of the metric polytope and the number of extreme rays of the metric cone.

`distinct` checks that the points of the list have different invariants, so that no two of them lie
in the same orbit.
-/
namespace NineSites.Topo

/-- The entry of the matrix at two sites. -/
@[inline] def cell (x : Array Int) (i j : Nat) : Int := x.getD (place i j) 0

/-! ### An invariant

If `r` is the matrix of the point, a relabeling with signs acts on `r`, on `r²` and on `r³` in the
same way. Hence the products of entries of `r` with entries of `r²` and `r³` at the same place are
only permuted. -/

def sumI (f : Nat → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def sumW (f : Nat → UInt64) : UInt64 := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def word (a : Int) : UInt64 := (if a < 0 then 2 * a.natAbs + 1 else 2 * a.natAbs).toUInt64

/-- A number that does not change if all three arguments change their signs. -/
def blend (r q c : Int) : UInt64 :=
  mix (word (r * q) * 1000003 + r.natAbs.toUInt64 * 7919 + q.natAbs.toUInt64 +
    word (r * c) * 1000000007)

def siteKey (x : Array Int) (i : Nat) : UInt64 :=
  let q := (Array.range 9).map fun j => sumI fun k => cell x i k * cell x k j
  mix (sumW fun j => blend (cell x i j) (q.getD j 0) (sumI fun k => q.getD k 0 * cell x k j))

def key (x : Array Int) : UInt64 := sumW (siteKey x)

/-- The entries have no common divisor. -/
def primitive (x : Array Int) : Bool :=
  (List.range 37).foldl (fun g p => Nat.gcd g (x.getD p 0).natAbs) 0 == 1

def ascending : List UInt64 → Bool
  | a :: b :: l => a < b && ascending (b :: l)
  | _ => true

/-- No two points lie in the same orbit. -/
def distinct (data : Array (Array Int)) : Bool :=
  data.toList.all primitive && ascending ((data.toList.map key).mergeSort fun a b => a ≤ b)

/-! ### The symmetries of a point -/

/-- The number of ways to extend the list `l` by `k` further elements of `A` such that `P` holds at
each step. The list has the last element first. -/
@[specialize] def extensions {α : Type} (P : List α → α → Bool) (A : List α) : Nat → List α → Nat
  | 0, _ => 1
  | k + 1, l => A.foldl (fun n a => if P l a then n + extensions P A k (a :: l) else n) 0

/-- Site `k` may get the image `v` and the sign `s`, given the images and signs of sites
`j - 1, …, 0`. -/
def fits (x : Array Int) (v : Fin 9) (s : Bool) (k : Nat) : Nat → List (Fin 9 × Bool) → Bool
  | j + 1, (w, t) :: l =>
    w != v && cell x k j == flip (s != t) (cell x v w) && fits x v s k j l
  | _, _ => true

def choices : List (Fin 9 × Bool) := (List.finRange 9).flatMap fun v => [(v, false), (v, true)]

/-- The number of relabelings with signs that fix the matrix. -/
def symmetries (x : Array Int) : Nat :=
  extensions (fun l a => fits x a.1 a.2 l.length l.length l) choices 9 []

/-! ### The cuts joined to a point -/

/-- `x` is a multiple of `a`. The first entry of `a` is one. -/
def same (x a : Array Int) : Bool :=
  (List.range 37).all fun p => x.getD p 0 == x.getD 0 0 * a.getD p 0

/-- Some cut in `hot` differs from `a` and from `x`, and the rows `c` vanish at it. -/
def between (x : Array Int) (hot : List (Mask × Array Int)) (m : Mask) (a : Array Int)
    (c : List Row) : Bool :=
  match hot.find? fun p => m.sub p.1 && !same p.2 a && !same x p.2 with
  | some p => !same p.2 a && !same x p.2 && c.all fun r => ev p.2 r == 0
  | none => false

/-- Whether the cut `a` and the point `x` are joined by an edge. `T` are the tight rows of `x`. If
at least 35 of them vanish at `a`, we first look in `hot` for a third cut in the smallest face that
contains both. If there is none, the rank decides. -/
def near (x : Array Int) (T : List Row) (hot : List (Mask × Array Int)) (m : Mask) (a : Array Int) :
    Option Bool :=
  let c := T.filter fun r => ev a r == 0
  if c.length < 35 then some false
  else if same x a then some false
  else if between x hot m a c then some false
  else
    let vs := rowVecs (c.reverse.take 192)
    let w := firstMask vs.size
    if highRank vs w 35 then some true
    else if c.length ≤ 192 && lowRank vs w 35 then some false
    else none

def nears (x : Array Int) (T : List Row) (hot : List (Mask × Array Int)) :
    List (Mask × Array Int) → Option Nat
  | [] => some 0
  | (m, a) :: l =>
    match near x T hot m a with
    | none => none
    | some b =>
      match nears x T hot l with
      | none => none
      | some n => some (n + b.toNat)

/-- The number of cuts joined to `x`. -/
def degree (x : Array Int) : Option Nat :=
  let T := tightRows x
  let ms := cutPoints.map fun a => (zeros a T 0 ⟨0, 0, 0⟩, a)
  nears x T (ms.filter fun p => 35 ≤ p.1.count) ms

/-- The size of the orbit of `x`, and the number of its points joined to the cut with all signs
equal. Here `185794560 = 2⁹ · 9!` and `725760 = 2 · 9!`. -/
def row (x : Array Int) : Option (Nat × Nat) :=
  match degree x with
  | none => none
  | some n => let N := symmetries x; some (185794560 / N, 725760 * n / N)

/-- The sums over the points `a, …, a + n - 1`. -/
def part (data : Array (Array Int)) (a : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (0, 0)
  | n + 1 =>
    match part data a n, row (data.getD (a + n) #[]) with
    | some (u, v), some (u', v') => some (u + u', v + v')
    | _, _ => none

end NineSites.Topo
