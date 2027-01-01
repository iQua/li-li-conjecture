import NineSites.Traverse
import NineSites.Coord

set_option autoImplicit false

/-!
# Neighbors of a listed point

Core Lean only. `visit` enumerates the neighbors of a point and looks for each of them in the
list of orbit representatives, up to a relabeling with signs. The search is not trusted. A match
is accepted when the zero set of the image is right.
-/
namespace NineSites.Topo

/-! ### Rows -/

/-- A row: three sites in order and two signs. -/
structure Code where
  i : Nat
  j : Nat
  k : Nat
  b : Bool
  c : Bool
deriving Inhabited

def Code.row (q : Code) : Row := ⟨entry q.i q.j, entry q.i q.k, entry q.j q.k, q.b, q.c⟩

/-- All 336 rows. -/
def codes : List Code :=
  (List.range 9).flatMap fun k => (List.range k).flatMap fun j => (List.range j).flatMap fun i =>
    [⟨i, j, k, false, false⟩, ⟨i, j, k, false, true⟩, ⟨i, j, k, true, false⟩, ⟨i, j, k, true, true⟩]

/-! ### Relabelings with signs -/

/-- `im i` is the image of site `i` and `neg i` its sign. -/
structure Signed where
  im : Array Nat
  neg : Array Bool
deriving Inhabited, BEq

@[inline] def Signed.at (s : Signed) (i : Nat) : Nat := s.im.getD i 0
@[inline] def Signed.sign (s : Signed) (i : Nat) : Bool := s.neg.getD i false

/-- The images are the nine sites. -/
def Signed.ok (s : Signed) : Bool :=
  (List.range 9).all (fun i => s.at i < 9) &&
  (List.range 9).all fun k => (List.range 9).any fun i => s.at i == k

/-- The position of a pair of sites. -/
@[inline] def place (i j : Nat) : Nat := if i = j then 0 else if i < j then entry i j else entry j i

/-- The pairs in the order of the coordinates. -/
def pairList : List (Nat × Nat) := (List.range 9).flatMap fun j => (List.range j).map fun i => (i, j)

def pairArray : Array (Nat × Nat) := pairList.toArray

@[inline] def flip (b : Bool) (v : Int) : Int := if b then -v else v

/-- The coordinates after a relabeling with signs. -/
def pulled (x : Array Int) (s : Signed) : Array Int :=
  pairArray.foldl (fun a p => a.push
    (flip (s.sign p.1 != s.sign p.2) (x.getD (place (s.at p.1) (s.at p.2)) 0))) #[x.getD 0 0]

/-- The same three terms in some order. -/
def sameTerms (a b c a' b' c' : Nat × Bool) : Bool :=
  (a == a' && ((b == b' && c == c') || (b == c' && c == b'))) ||
  (a == b' && ((b == a' && c == c') || (b == c' && c == a'))) ||
  (a == c' && ((b == a' && c == b') || (b == b' && c == a')))

/-- The value of `q'` at a point is the value of `q` at its image under `s`. -/
def sameRow (s : Signed) (q : Code) (r : Row) : Bool :=
  sameTerms
    (place (s.at q.i) (s.at q.j), q.b != (s.sign q.i != s.sign q.j))
    (place (s.at q.i) (s.at q.k), q.c != (s.sign q.i != s.sign q.k))
    (place (s.at q.j) (s.at q.k), (q.b != q.c) != (s.sign q.j != s.sign q.k))
    (r.p, r.b) (r.q, r.c) (r.s, r.b != r.c)

def Code.img (s : Signed) (q : Code) : List (Nat × Bool) :=
  [(s.at q.i, s.sign q.i), (s.at q.j, q.b != s.sign q.j), (s.at q.k, q.c != s.sign q.k)]

/-- Position of the image row. -/
def findRow (rows : Array Code) (s : Signed) (q : Code) : Nat :=
  match (q.img s).mergeSort fun u v => u.1 ≤ v.1 with
  | [(i, a), (j, b), (k, c)] =>
    rows.findIdx fun r => r.i == i && r.j == j && r.k == k && r.b == (a != b) && r.c == (a != c)
  | _ => rows.size

/-- Coordinates of the rows of the tangent cone and its symmetries. -/
def rowTable (tight : Array Code) (s : Signed) : Array Nat := tight.map (findRow tight s)

def tableOk (tight : Array Code) (rows : Array Row) (s : Signed) (tab : Array Nat) : Bool :=
  tab.size == rows.size &&
  (List.range rows.size).all fun p =>
    tab.getD p 0 < rows.size && sameRow s (tight.getD p default) (rows.getD (tab.getD p 0) default)

/-! ### Search -/

def colorOf (n : Nat) : UInt32 := (mix n.toUInt64).toUInt32
def colorTable : Array UInt32 := Array.ofFn fun i : Fin 512 => colorOf i.val
@[inline] def color (v : Int) : UInt32 := colorTable.getD v.natAbs 0

abbrev Colors := Array UInt32

@[inline] def addTo (V : Colors) (i : Nat) (c : UInt32) : Colors := V.modify i (· + c)

/-- Invariants of the sites and a key of the point. -/
def classify (x : Array Int) : Colors × Nat := Id.run do
  let d := x.getD 0 0
  let mut V : Colors := Array.replicate 9 0
  let mut e := 1
  for (i, j) in pairArray do
    let c := color (x.getD e 0)
    V := addTo (addTo V i c) j c
    e := e + 1
  let h := V.getD 0 0
  if d ≤ 9 || V.all (· == h) then
    for (j, k) in pairArray do
      let u := x.getD (entry j k) 0
      for i in [0:j] do
        let v := u * x.getD (entry i j) 0 * x.getD (entry i k) 0
        if v != 0 then
          let c : UInt32 := if 0 < v then 0x7f4a7c15 else 0xbf58476d
          V := addTo (addTo (addTo V i c) j c) k c
  if d ≤ 6 then
    let T := V
    for (i, j) in pairArray do
      let m := (color (x.getD (entry i j) 0)).toUInt64
      V := addTo V i (mix (m + 3 * (T.getD j 0).toUInt64)).toUInt32
      V := addTo V j (mix (m + 3 * (T.getD i 0).toUInt64)).toUInt32
  let mut key := mix d.natAbs.toUInt64
  for c in V do key := key + mix c.toUInt64
  return (V, (key >>> 2).toNat)

/-- Extend a partial relabeling `l` (site, image, sign) of `x` to `y`. -/
def extend (x y : Array Int) : List (Nat × List Nat) → List (Nat × Nat × Bool) →
    Option (List (Nat × Nat × Bool))
  | [], l => some l
  | (i, js) :: rest, l =>
    let rec fit (i j : Nat) : List (Nat × Nat × Bool) → Option Bool → Option (Option Bool)
      | [], s => some s
      | (i', j', t) :: l, s =>
        let a := x.getD (place i i') 0
        let b := y.getD (place j j') 0
        if a = 0 then if b = 0 then fit i j l s else none
        else match s with
          | some s => if a = flip (s != t) b then fit i j l (some s) else none
          | none => if a = b then fit i j l (some t) else if a = -b then fit i j l (some !t) else none
    let rec try_ : List Nat → Option (List (Nat × Nat × Bool))
      | [] => none
      | j :: js =>
        if l.any fun p => p.2.1 == j then try_ js else
        match fit i j l none with
        | none => try_ js
        | some (some s) =>
          match extend x y rest ((i, j, s) :: l) with
          | some r => some r
          | none => try_ js
        | some none =>
          match extend x y rest ((i, j, false) :: l) with
          | some r => some r
          | none =>
            if l.isEmpty then try_ js else
            match extend x y rest ((i, j, true) :: l) with
            | some r => some r
            | none => try_ js
    try_ js

/-- A relabeling with signs that takes `y` to `x`. -/
def iso (x : Array Int) (A : Colors) (y : Array Int) (B : Colors) : Option Signed :=
  let opts := (List.range 9).map fun i =>
    (i, (List.range 9).filter fun j => A.getD i 0 == B.getD j 0)
  if opts.any fun p => p.2.isEmpty then none else
  let opts := opts.mergeSort fun p q => p.2.length ≤ q.2.length
  match extend x y opts [] with
  | none => none
  | some l => some (l.foldl (fun s p => ⟨s.im.setIfInBounds p.1 p.2.1, s.neg.setIfInBounds p.1 p.2.2⟩)
      ⟨Array.replicate 9 0, Array.replicate 9 false⟩)

structure Atlas where
  head : Array Nat
  next : Array Nat
  key : Array Nat
  colors : Array Colors

def Atlas.slot (k : Nat) : Nat := (k.toUInt64 &&& 0x3fffff).toNat

def Atlas.build (data : Array (Array Int)) : Atlas := Id.run do
  let mut head := Array.replicate 4194304 0
  let mut next := Array.emptyWithCapacity data.size
  let mut key := Array.emptyWithCapacity data.size
  let mut colors := Array.emptyWithCapacity data.size
  let mut n := 0
  for x in data do
    let (V, k) := classify x
    let h := Atlas.slot k
    n := n + 1
    next := next.push (head.getD h 0)
    head := head.setIfInBounds h n
    key := key.push k
    colors := colors.push V
  return ⟨head, next, key, colors⟩

def Atlas.search (A : Atlas) (data : Array (Array Int)) (x : Array Int) (V : Colors) (k : Nat) :
    Nat → Nat → Option (Nat × Signed)
  | 0, _ => none
  | fuel + 1, n =>
    if n = 0 then none else
    let i := n - 1
    if A.key.getD i 0 = k then
      match iso x V (data.getD i #[]) (A.colors.getD i #[]) with
      | some s => some (i, s)
      | none => A.search data x V k fuel (A.next.getD i 0)
    else A.search data x V k fuel (A.next.getD i 0)

def Atlas.find (A : Atlas) (data : Array (Array Int)) (x : Array Int) : Option (Nat × Signed) :=
  let (V, k) := classify x
  A.search data x V k 100000 (A.head.getD (Atlas.slot k) 0)

/-! ### All neighbors of a point -/

/-- The least ratio of `t` to the values of a point on the other rows. -/
def nextRatio (t : Array Int) : List (Int × Row) → Int → Int → Int × Int
  | [], a, c => (a, c)
  | (v, r) :: l, a, c =>
    let s := ev t r
    if c = 0 || s * c < a * v then nextRatio t l s v else nextRatio t l a c

/-- The neighbor of `x` in the direction `t`. -/
def neighbor (x : Array Int) (off : List (Int × Row)) (t : Array Int) : Array Int :=
  let (a, c) := nextRatio t off 0 0
  join (-a) c t x

/-- Find all items in the list. The result has the relabelings that belong to the first point. -/
def cover (data : Array (Array Int)) (find : Array Int → Option (Nat × Signed)) (x : Array Int)
    (off : List (Int × Row)) (ws : List (Nat × Row)) : List Item → List Signed → Option (List Signed)
  | [], acc => some acc
  | (c, t) :: l, acc =>
    match find (neighbor x off t) with
    | none => none
    | some (j, s) =>
      if s.ok && decide (j < data.size) &&
          zeroSet (pulled (data.getD j #[]) s) ws ⟨0, 0, 0⟩ == some c then
        cover data find x off ws l (if j = 0 then s :: acc else acc)
      else none

/-- The first `n` rows. -/
def firstMask : Nat → Mask
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => (firstMask n).set n

def isPoint (x : Array Int) : Bool :=
  x.size == 37 && decide (0 < x.getD 0 0) && codes.all fun q => decide (0 ≤ ev x q.row)

/-- Enumerate the neighbors of `x` up to the given symmetries and find them in the list. -/
def visit (data : Array (Array Int)) (find : Array Int → Option (Nat × Signed)) (x : Array Int)
    (lim : Nat) (auts : List Signed) : Option (Nat × List Signed) :=
  if !isPoint x then none else
  let tight := (codes.filter fun q => ev x q.row == 0).toArray
  let rows := tight.map Code.row
  if 192 < rows.size then none else
  let w := firstMask rows.size
  let G := auts.map fun s => Sym.make (rowTable tight s)
  if !(auts.all fun s => s.ok && tableOk tight rows s (rowTable tight s)) ||
      !(G.all fun g => g.ok && g.act w == w) then none else
  match (enum rows lim 40 w 36 G Frame.init).1 with
  | none => none
  | some items =>
    let off := codes.filterMap fun q => let v := ev x q.row; if v = 0 then none else some (v, q.row)
    let ws := (List.range rows.size).map fun p => (p, rows.getD p default)
    (cover data find x off ws items []).map fun l => (items.length, l)

end NineSites.Topo
