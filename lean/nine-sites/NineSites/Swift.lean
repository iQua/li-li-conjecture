import NineSites.Quick
import NineSites.Match

set_option autoImplicit false

/-!
# A quicker traversal

Core Lean only. As in `NineSites.Traverse`, the rays of a cone are listed up to a group of row
permutations by walking from ray to ray. Three things are new.

* The representative of an orbit is found with a few group elements only.
* Rays with an expensive tangent cone are put aside. In the end a homology test shows that they
  need not be visited: the zero sets put aside generate a complex without homology in the critical
  degree. This complex is built orbit by orbit, and each step is a test in the link of one ray.
* The tangent cones and the links are treated by several threads.

Rows are below 128.
-/
namespace NineSites.Topo

/-! ### Row permutations on half bytes -/

def Mask.zero : Mask := ⟨0, 0, 0⟩

/-- A permutation of the rows below 128, tabulated on half bytes. -/
structure Turn where
  tab : Array Mask
deriving Inhabited

/-- Four rows, starting with `4 i`. -/
def nib (i b : Nat) : Mask :=
  if i < 16 then ⟨b.toUInt64 <<< (4 * i).toUInt64, 0, 0⟩ else ⟨0, b.toUInt64 <<< (4 * (i - 16)).toUInt64, 0⟩

def Turn.make (g : Sym) : Turn :=
  ⟨Array.ofFn fun p : Fin 512 => g.act (nib (p.val / 16) (p.val % 16))⟩

@[inline] def Turn.part (g : Turn) (i : UInt64) (w s : UInt64) : Mask :=
  g.tab.getD ((i <<< 4) ||| ((w >>> s) &&& 15)).toNat Mask.zero

@[inline] def or4 (m n p q : Mask) : Mask :=
  ⟨(m.a ||| n.a) ||| (p.a ||| q.a), (m.b ||| n.b) ||| (p.b ||| q.b), 0⟩

@[inline] def Turn.half (g : Turn) (i : UInt64) (w : UInt64) : Mask :=
  or4 (or4 (g.part i w 0) (g.part (i + 1) w 4) (g.part (i + 2) w 8) (g.part (i + 3) w 12))
    (or4 (g.part (i + 4) w 16) (g.part (i + 5) w 20) (g.part (i + 6) w 24) (g.part (i + 7) w 28))
    (or4 (g.part (i + 8) w 32) (g.part (i + 9) w 36) (g.part (i + 10) w 40) (g.part (i + 11) w 44))
    (or4 (g.part (i + 12) w 48) (g.part (i + 13) w 52) (g.part (i + 14) w 56) (g.part (i + 15) w 60))

def Turn.act (g : Turn) (m : Mask) : Mask :=
  let x := g.half 0 m.a
  let y := g.half 16 m.b
  ⟨x.a ||| y.a, x.b ||| y.b, 0⟩

/-! ### Representatives of orbits -/

/-- Some masks attached to a row, and a group element that takes the row to a fixed place. -/
structure Probe where
  a1 : UInt64
  b1 : UInt64
  a2 : UInt64
  b2 : UInt64
  a3 : UInt64
  b3 : UInt64
  to : Turn
deriving Inhabited

@[inline] def Probe.score (p : Probe) (a b : UInt64) : UInt64 :=
  ((pop64 (a &&& p.a1) + pop64 (b &&& p.b1)) <<< 16) ||| ((pop64 (a &&& p.a2) + pop64 (b &&& p.b2)) <<< 8) |||
  (pop64 (a &&& p.a3) + pop64 (b &&& p.b3))

/-- The probes with the least score. -/
def best (z : Mask) (a b : UInt64) : List Probe → UInt64 → List (Turn × Mask) → UInt64 × List (Turn × Mask)
  | [], s, l => (s, l)
  | p :: ps, s, l =>
    let t := p.score a b
    if s < t then best z a b ps s l
    else if t < s then best z a b ps t [(p.to, z)]
    else best z a b ps s ((p.to, z) :: l)

/-- The least mask, and how often it occurs. -/
def leastOf : List Mask → Mask → Nat → Mask × Nat
  | [], m, k => (m, k)
  | n :: l, m, k => if n.lt m then leastOf l n 1 else if n == m then leastOf l m (k + 1) else leastOf l m k

def turnAll : List (Turn × Mask) → List Mask → List Mask
  | [], l => l
  | (g, z) :: r, l => turnAll r (g.act z :: l)

/-- An image of `z` that should depend on the orbit only, and the order of the stabilizer. -/
def settle (z : Mask) : List (List Probe) → List Mask → Mask × Nat
  | [], [] => (z, 1)
  | [], y :: l => leastOf l y 1
  | ps :: c, zs => settle z c (turnAll (zs.foldl (fun r z => best z z.a z.b ps r.1 r.2) (~~~0, [])).2 [])

def Sym.orbit (G : List Sym) (p : Nat) : Mask :=
  G.foldl (fun (m : Mask) g => m.set (g.row p)) ((⟨0, 0, 0⟩ : Mask).set p)

/-- The row with the largest orbit, and the size of the orbit. -/
def widest (G : List Sym) : Nat → Nat × Nat → Nat × Nat
  | 0, b => b
  | p + 1, b => let k := (Sym.orbit G p).count; widest G p (if b.2 < k then (p, k) else b)

/-- Three random unions of orbits. -/
def marks (S : List Sym) (n : Nat) : Array Mask := Id.run do
  let mut rnd : UInt64 := 1
  let mut T : Array Mask := Array.replicate 3 ⟨0, 0, 0⟩
  let mut seen : Mask := ⟨0, 0, 0⟩
  for p in [0:n] do
    if !seen.has p then
      let o := Sym.orbit S p
      seen := seen.join o
      rnd := mix rnd
      for i in [0:3] do
        if (rnd >>> i.toUInt64) &&& 1 == 1 then T := T.modify i (·.join o)
  return T

/-- The rows that `g` takes to `m`. -/
def before (n : Nat) (g : Sym) (m : Mask) : Mask :=
  (List.range n).foldl (fun r i => if m.has (g.row i) then r.set i else r) ⟨0, 0, 0⟩

def probe (n : Nat) (T : Array Mask) (g : Sym) : Probe :=
  let m1 := before n g (T.getD 0 default)
  let m2 := before n g (T.getD 1 default)
  let m3 := before n g (T.getD 2 default)
  ⟨m1.a, m1.b, m2.a, m2.b, m3.a, m3.b, Turn.make g⟩

/-- Masks invariant under the stabilizer of a row `p`, moved to all rows of its orbit, and so on
for the stabilizer. -/
def chain (n : Nat) : Nat → List Sym → List (List Probe)
  | 0, _ => []
  | fuel + 1, G =>
    let (p, k) := widest G n (0, 0)
    if k ≤ 1 then [] else
    let S := G.filter fun g => g.row p == p
    let T := marks S n
    ((List.range n).filterMap fun q => (G.find? fun g => g.row q == p).map (probe n T)) :: chain n fuel S

/-- The images of the rows. -/
def places (g : Sym) : Array Nat :=
  Array.ofFn fun p : Fin 192 => (bits 192 (g.act ((⟨0, 0, 0⟩ : Mask).set p.val))).headD 192

/-- Is the list closed under composition, as far as the rows `ps` are concerned? -/
def isGroup (ps : List Nat) (G : List Sym) : Bool :=
  let T := G.map places
  let K := T.map fun t => ps.map fun p => t.getD p 192
  let s := Std.HashSet.ofList K
  T.all fun t => K.all fun k => s.contains (k.map fun p => t.getD p 192)

/-! ### The state -/

/-- A neighbor: a representative of its orbit, the order of the stabilizer, its zero set, and the
combination that gives its coordinates. -/
structure Nb where
  c : Mask
  k : Nat
  z : Mask
  s : Int
  t : Int
  x : Array Int
deriving Inhabited

abbrev Entry := Item × Nat

/-- A long list of sets, four of them in one cell. -/
inductive Shelf where
  | nil
  | one (a b : UInt64) (l : Shelf)
  | four (a b c d e f g h : UInt64) (l : Shelf)
deriving Inhabited

structure Walk where
  known : Std.HashSet Mask
  reps : List Item
  done : Std.HashSet Mask
  easy : Array (List Entry)
  hard : List Entry
  must : List Entry
  pending : Nat
  cover : Array Nat
  /-- The rays put aside, and all their images. -/
  aside : Std.HashSet Mask
  wall : Shelf

structure Limits where
  direct : Nat
  lim1 : Nat
  lim2 : Nat
  budget : Nat

structure Plan where
  rows : Array Row
  ws : List (Nat × Row)
  w : Mask
  d : Nat
  G : List Sym
  order : Nat
  orbit : Array Mask
  chain : List (List Probe)
  turns : List Turn
  group : Bool
  L : Limits

def Walk.empty (m : Nat) : Walk :=
  ⟨{}, [], {}, Array.replicate 128 [], [], [], 0, Array.replicate m 0, {}, .nil⟩

def Plan.closure (e : Plan) (m : Mask) : Mask :=
  (bits e.rows.size e.w).foldl (fun a p => if m.has p then a else a.join (e.orbit.getD p a)) ⟨0, 0, 0⟩

/-! ### The neighbors of one ray -/

/-- The neighbors of `x`, from the rays of its tangent cone. -/
def Plan.around (e : Plan) (x : Array Int) (v : Int) (p : Nat) (r : Row) (xs : List (Int × Nat × Row)) :
    List Item → List Nb → List Nb
  | [], l => l
  | (z, t) :: is, l =>
    let (a, c, m) := ratio t xs (ev t r) v ((⟨0, 0, 0⟩ : Mask).set p)
    let y := z.join m
    let (n, k) := settle y e.chain [y]
    e.around x v p r xs is (⟨n, k, y, a, c, t⟩ :: l)

def Plan.expand (e : Plan) (x : Array Int) (l : List Item) : Option (List Nb) :=
  match e.ws.filterMap fun p => let v := ev x p.2; if 0 < v then some (v, p) else none with
  | (v, p, r) :: xs => some (e.around x v p r xs l [])
  | [] => none

abbrev Found := Entry × Option (List Nb)

/-- Try the direct method on several rays. -/
def Plan.look (e : Plan) (lim : Nat) : List Entry → Frame → List Found → List Found × Frame
  | [], f, l => (l, f)
  | it :: r, f, l =>
    let (a, f) := solve e.rows it.1.1 (e.d - 1) lim f
    e.look lim r f ((it, a.bind (e.expand it.1.2)) :: l)

def chunks {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take n :: chunks n fuel (l.drop n)

/-- `look` with several threads, `n` rays at a time. -/
def Plan.lookAll (e : Plan) (lim n : Nat) (now : List Entry) (f : Frame) : List Found × Frame :=
  let ts := (chunks n now.length now).map fun c => Task.spawn fun _ => e.look lim c f []
  (ts.flatMap fun t => t.get.1, match ts with | t :: _ => t.get.2 | [] => f)

/-- Record the neighbors that are new. -/
def Plan.record (e : Plan) (x : Array Int) : List Nb → Walk → Walk
  | [], s => s
  | ⟨c, k, z, a, b, t⟩ :: l, s =>
    if s.known.contains c then e.record x l s else
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    let y := join (-a) b t x
    let n := e.order / max k 1
    let i := min 127 (z.count - (e.d - 1))
    e.record x l ⟨known.insert c, (z, y) :: reps, done, easy.modify i (((z, y), n) :: ·), hard, must,
      pending + n, bump true e.rows.size (e.closure z) cover, aside, wall⟩

/-- Mark a ray as visited and record its neighbors. -/
def Plan.finish (e : Plan) (it : Entry) (l : List Nb) (s : Walk) : Walk :=
  let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
  let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := e.record it.1.2 l
    ⟨known, reps, done, easy, hard, must, pending - it.2, bump false e.rows.size (e.closure it.1.1) cover, aside, wall⟩
  ⟨known, reps, done.insert it.1.1, easy, hard, must, pending, cover, aside, wall⟩

def Plan.absorb (e : Plan) : List Found → Walk → Walk
  | [], s => s
  | (it, some l) :: r, s => e.absorb r (e.finish it l s)
  | (it, none) :: r, s =>
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    e.absorb r ⟨known, reps, done, easy, it :: hard, must, pending, cover, aside, wall⟩

/-! ### Rays put aside -/

/-- The sets in the wall that share at least `k` rows with `x y`, cut down to them. -/
def Cells.near (k x y : UInt64) : Cells → Cells → Cells
  | .nil, l => l
  | .cons a b r, l =>
    if pop64 (a &&& x) + pop64 (b &&& y) < k then near k x y r l
    else near k x y r (.cons (a &&& x) (b &&& y) l)

/-- Sort the sets by a number. -/
@[specialize] def Cells.buckets (f : UInt64 → UInt64 → Nat) : Cells → Array Cells → Array Cells
  | .nil, t => t
  | .cons a b r, t => buckets f r (t.modify (f a b) (.cons a b))

/-- The sets in the first list that are not contained in a set of `s`. -/
def Cells.outside (s : Cells) : Cells → Cells → Cells
  | .nil, r => r
  | .cons a b l, r => if s.covers a b then outside s l r else outside s l (.cons a b r)

/-- Put the sets of the first list, last one first, in front of the others. -/
def Cells.pour : Cells → Cells → Cells
  | .nil, s => s
  | .cons a b l, s => pour l (.cons a b s)

/-- Add the sets of `c` that are not contained in others, behind the sets of `s`. -/
def Cells.extend (k : UInt64) (c s : Cells) : Cells :=
  match c with
  | .nil => s
  | c => match Cells.outside s c .nil with
    | .nil => s
    | n => Cells.pour (Cells.pour s .nil) (n.merge k .nil)

/-- The sets with `k` elements that are not contained in others. The large sets come first, since
they contain most of the others. -/
def Cells.tops (k : UInt64) (l : Cells) : Cells :=
  (l.buckets (fun a b => (pop64 a + pop64 b).toNat) (Array.replicate 193 .nil)).foldr (fun c s => c.extend k s) .nil

@[inline] def Cells.put (k x y a b : UInt64) (l : Cells) : Cells :=
  if pop64 (a &&& x) + pop64 (b &&& y) < k then l else .cons (a &&& x) (b &&& y) l

/-- Treat all sets of a shelf. -/
@[specialize] def Shelf.each (f : UInt64 → UInt64 → Cells → Cells) : Shelf → Cells → Cells
  | .nil, s => s
  | .one a b l, s => each f l (f a b s)
  | .four a b c d e f' g h l, s => each f l (f a b (f c d (f e f' (f g h s))))

/-- The traces on `x y` that have at least `k` elements. -/
def Shelf.near (k x y : UInt64) (l : Shelf) (s : Cells) : Cells := l.each (Cells.put k x y) s

def Cells.shelve : Cells → Shelf → Shelf
  | .cons a b (.cons c d (.cons e f (.cons g h l))), s => shelve l (.four a b c d e f g h s)
  | .cons a b l, s => shelve l (.one a b s)
  | .nil, s => s

/-- The images of `z`, each with an element that gives it, and their numbers. The last image comes
first. -/
def imagesOf (z : Mask) : List Turn → Std.HashMap Mask Nat → List (Mask × Turn) →
    Std.HashMap Mask Nat × List (Mask × Turn)
  | [], t, l => (t, l)
  | g :: r, t, l =>
    let n := g.act z
    if t.contains n then imagesOf z r t l else imagesOf z r (t.insert n (t.size + 1)) ((n, g) :: l)

/-- The numbers decrease along the list. -/
def falling (ix : Std.HashMap Mask Nat) : List (Mask × Turn) → Nat → Bool
  | [], _ => true
  | (n, _) :: r, b => let i := ix.getD n 0; decide (i < b) && falling ix r i

/-- For every image of `z` the previous images, moved back. -/
def linksOf (ix : Std.HashMap Mask Nat) (R : List Mask) : List (Mask × Turn) → List (List Mask) → List (List Mask)
  | [], l => l
  | (n, g) :: r, l =>
    let i := ix.getD n 0
    let s := R.filter fun h => ix.getD (g.act h) 0 < i
    linksOf ix R r (if l.contains s then l else s :: l)

/-- Add the traces of some sets on `x y`. -/
def Cells.addTo (x y : UInt64) : List Mask → Cells → Cells
  | [], l => l
  | m :: r, l => addTo x y r (.cons (m.a &&& x) (m.b &&& y) l)

/-- Add the traces one by one, with a test in the link of each. -/
def Cells.grow (k budget : Nat) (x y : UInt64) : List Mask → Cells → Option Cells
  | [], l => some l
  | m :: r, l =>
    let a := m.a &&& x
    let b := m.b &&& y
    if ((l.near k.toUInt64 a b .nil).tops k.toUInt64).acyc 100000 k budget = 0 then none
    else grow k budget x y r (.cons a b l)

/-- A complex tested before that needs the fewest additions. -/
def closest (s : List Mask) : List (List Mask × Cells) → List Mask × Cells → List Mask × Cells
  | [], b => b
  | (t, l) :: r, b => closest s r (if b.1.length < t.length && t.all s.contains then (t, l) else b)

/-- Test the base together with the traces of each list, short lists first. -/
def testAll (k budget : Nat) (x y : UInt64) (base : Cells) : List (List Mask) → List (List Mask × Cells) → Bool
  | [], _ => true
  | s :: r, old =>
    let (t, l) := closest s old ([], base)
    match l.grow (k - 1) budget x y (s.filter fun m => !t.contains m) with
    | some l => testAll k budget x y base r ((s, l) :: old)
    | none =>
      let l := Cells.addTo x y s base
      if (l.tops k.toUInt64).acyc 100000 k budget = 0 then false else testAll k budget x y base r ((s, l) :: old)

/-- Can the images `ims` of `z` be put aside? -/
def Plan.test (e : Plan) (wall : Shelf) (z : Mask) (ix : Std.HashMap Mask Nat) (ims : List (Mask × Turn)) : Bool :=
  let k := e.d - 3
  let base := (wall.near k.toUInt64 z.a z.b .nil).tops k.toUInt64
  if base.acyc 100000 k e.L.budget = 0 then false else
  let R := (ims.map (·.1)).filter fun h =>
    k ≤ (pop64 (h.a &&& z.a) + pop64 (h.b &&& z.b)).toNat && !base.covers (h.a &&& z.a) (h.b &&& z.b)
  falling ix ims (e.order + 1) && ims.any (·.1 == z) &&
    testAll k e.L.budget z.a z.b base ((linksOf ix R ims []).mergeSort fun a b => a.length ≤ b.length) [([], base)]

def Cells.addAll : List (Mask × Turn) → Cells → Cells
  | [], l => l
  | (m, _) :: r, l => addAll r (.cons m.a m.b l)

/-- Tests of several rays at once. Each test assumes that the ones before it succeed. -/
def Plan.tests (e : Plan) : List Entry → Shelf → List (Entry × Shelf × Task Bool)
  | [], _ => []
  | it :: r, wall =>
    let (ix, ims) := imagesOf it.1.1 e.turns {} []
    let t := Task.spawn fun _ => e.test wall it.1.1 ix ims
    let next := (Cells.addAll ims .nil).shelve wall
    (it, next, t) :: e.tests r next

/-- Accept the tests up to the first failure. The rays that are left. -/
def accept : List (Entry × Shelf × Task Bool) → Walk → List Entry × Walk
  | [], s => ([], s)
  | (it, next, t) :: r, s =>
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    if t.get then accept r ⟨known, reps, done, easy, hard, must, pending, cover, aside.insert it.1.1, next⟩
    else (r.map (·.1), ⟨known, reps, done, easy, hard, it :: must, pending, cover, aside, wall⟩)

/-- Can this ray be put aside? -/
def Plan.idle (e : Plan) (wall : Shelf) (it : Entry) : Bool :=
  let (ix, ims) := imagesOf it.1.1 e.turns {} []
  e.test wall it.1.1 ix ims

/-- Independent tests of several rays. One of them can be put aside, the others that pass have to be
tested again. -/
def Plan.pick (e : Plan) (l : List Entry) (s : Walk) : List Entry × Walk :=
  let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
  let ts := l.map fun it => (it, Task.spawn fun _ => e.idle wall it)
  let bad := (ts.filter fun t => !t.2.get).map (·.1)
  match (ts.filter fun t => t.2.get).map (·.1) with
  | [] => ([], ⟨known, reps, done, easy, hard, bad ++ must, pending, cover, aside, wall⟩)
  | it :: r => (r, ⟨known, reps, done, easy, hard, bad ++ must, pending, cover, aside.insert it.1.1,
      (Cells.addAll (imagesOf it.1.1 e.turns {} []).2 .nil).shelve wall⟩)

/-- Put aside as many rays as possible, the others have to be visited. If `one`, then most tests
are expected to fail. -/
def Plan.sift (e : Plan) (one : Bool) : Nat → List Entry → Walk → Walk
  | 0, l, s =>
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    ⟨known, reps, done, easy, hard, l ++ must, pending, cover, aside, wall⟩
  | fuel + 1, l, s =>
    if l.isEmpty then s else
    let (r, s) := if one then e.pick (l.take 12) s else accept (e.tests (l.take 12) s.wall) s
    e.sift one fuel (r ++ l.drop 12) s

def bySize (up : Bool) (l : List Entry) : List Entry :=
  l.mergeSort fun p q => if up then p.1.1.count ≤ q.1.1.count else q.1.1.count ≤ p.1.1.count

/-- Repeat `sift` with the rays that failed as long as this helps. -/
def Plan.sweep (e : Plan) (one : Bool) : Nat → List Entry → Walk → Walk
  | 0, l, s =>
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    ⟨known, reps, done, easy, hard, l ++ must, pending, cover, aside, wall⟩
  | fuel + 1, l, s =>
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ :=
      e.sift one (l.length + 1) (bySize false l) s
    if must.isEmpty || 3 * l.length ≤ 4 * must.length then
      ⟨known, reps, done, easy, hard, bySize true must, pending, cover, aside, wall⟩
    else e.sweep true fuel must ⟨known, reps, done, easy, hard, [], pending, cover, aside, wall⟩

/-! ### The end of the walk -/

def Cells.holds (x y : UInt64) : Cells → Bool
  | .nil => false
  | .cons a b l => (a == x && b == y) || holds x y l

def Shelf.holds (x y : UInt64) : Shelf → Bool
  | .nil => false
  | .one a b l => (a == x && b == y) || holds x y l
  | .four a b c d e f g h l =>
    ((a == x && b == y) || (c == x && d == y)) || ((e == x && f == y) || (g == x && h == y)) || holds x y l

/-- All rays are visited or put aside, and one ray is not put aside. -/
def Walk.closed (s : Walk) : Bool :=
  (s.reps.all fun r => s.done.contains r.1 || s.aside.contains r.1) &&
    s.reps.any fun r => s.done.contains r.1 && !s.wall.holds r.1.a r.1.b

/-- All images of the rays that have not been visited. -/
def Plan.left (e : Plan) (s : Walk) : List Item → Cells → Cells
  | [], l => l
  | r :: rs, l => e.left s rs (if s.done.contains r.1 then l else Cells.addAll (imagesOf r.1 e.turns {} []).2 l)

/-- Few rays are left, or they have a row in common. -/
def Plan.quit (e : Plan) (s : Walk) : Bool :=
  let l := e.left s s.reps .nil
  let m := l.meet (~~~0) (~~~0)
  e.group && (decide (l.lengthFrom 0 + 2 ≤ e.d) || m.1 ||| m.2 != 0) &&
    (s.reps.all fun r => s.done.contains r.1 || l.holds r.1.a r.1.b) &&
    s.reps.any fun r => s.done.contains r.1 && !l.holds r.1.a r.1.b

def Plan.early (e : Plan) (s : Walk) : Bool :=
  !s.done.isEmpty && (decide (s.pending + 2 ≤ e.d) || e.ws.any fun p => s.cover.getD p.1 1 = 0)

/-- The next rays to visit, those with few zeros first. -/
def popEasy (n : Nat) (a : Array (List Entry)) : Nat → Nat → List Entry × Array (List Entry)
  | 0, _ => ([], a)
  | fuel + 1, k => match a.getD k [] with
    | [] => popEasy n a fuel (k + 1)
    | l => (l.take n, a.setIfInBounds k (l.drop n))

/-- Visit one ray, if necessary by recursion. -/
def Plan.deep (e : Plan) (rec : Solver) (it : Entry) (f : Frame) : Option (List Nb) × Frame :=
  let (a, f) := match solve e.rows it.1.1 (e.d - 1) e.L.lim2 f with
    | (some l, f) => (some l, f)
    | (none, f) => rec it.1.1 (e.d - 1) (e.G.filter fun g => g.act it.1.1 == it.1.1) f
  (a.bind (e.expand it.1.2), f)

/-- Visit all these rays. Those without a result are visited by recursion. -/
def Plan.force (e : Plan) (rec : Solver) : List Found → Walk → Frame → Option Walk × Frame
  | [], s, f => (some s, f)
  | (it, some l) :: r, s, f => e.force rec r (e.finish it l s) f
  | (it, none) :: r, s, f =>
    match rec it.1.1 (e.d - 1) (e.G.filter fun g => g.act it.1.1 == it.1.1) f with
    | (none, f) => (none, f)
    | (some a, f) => match e.expand it.1.2 a with
      | none => (none, f)
      | some l => e.force rec r (e.finish it l s) f

def Plan.run (e : Plan) (rec : Solver) : Nat → Walk → Frame → Option (List Item) × Frame
  | 0, _, f => (none, f)
  | fuel + 1, s, f =>
    if e.early s && e.quit s then (some s.reps, f) else
    let ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩ := s
    let (now, easy) := popEasy 128 easy 128 0
    match now, hard, must with
    | it :: now, hard, must =>
      let (l, f) := e.lookAll e.L.lim1 32 (it :: now) f
      e.run rec fuel (e.absorb l ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩) f
    | [], it :: hard, must =>
      if done.isEmpty || !e.group || e.d < 5 then
        match e.deep rec it f with
        | (none, f) => (none, f)
        | (some l, f) => e.run rec fuel (e.finish it l ⟨known, reps, done, easy, hard, must, pending, cover, aside, wall⟩) f
      else
        e.run rec fuel (e.sweep false 20 (it :: hard ++ must) ⟨known, reps, done, easy, [], [], pending, cover, aside, wall⟩) f
    | [], [], it :: must =>
      let (l, f) := e.lookAll e.L.lim2 1 ((it :: must).take 6) f
      match e.force rec l ⟨known, reps, done, easy, [], (it :: must).drop 6, pending, cover, aside, wall⟩ f with
      | (none, f) => (none, f)
      | (some s, f) => e.run rec fuel s f
    | [], [], [] =>
      if Walk.closed ⟨known, reps, done, easy, [], [], pending, cover, aside, wall⟩ then (some reps, f) else (none, f)

def makePlan (L : Limits) (rows : Array Row) (w : Mask) (d : Nat) (G : List Sym) : Plan :=
  let ps := bits rows.size w
  { rows, w, d, G, L
    ws := ps.map fun p => (p, rows.getD p default)
    order := G.length
    orbit := Array.ofFn fun p : Fin rows.size => Sym.orbit G p.val
    chain := chain rows.size 20 G
    turns := G.map Turn.make
    group := isGroup ps G }

/-- A ray with few zeros. -/
def easyRay (rows : Array Row) (ws : List (Nat × Row)) (w : Mask) (d : Nat) :
    Nat → Frame → Nat → Array Int → Frame × Array Int
  | 0, f, _, best => (f, best)
  | n + 1, f, low, best =>
    let (f, x) := f.seed rows w d (24 - n).toUInt64
    let c := match zeroSet x ws ⟨0, 0, 0⟩ with
      | some z => if z == w then 1000 else z.count
      | none => 1000
    let (low, best) := if c < low then (c, x) else (low, best)
    if low ≤ d then (f, best) else easyRay rows ws w d n f low best

/-- The rays of the cone with rows `w`, up to the group. -/
def list (L : Limits) (rows : Array Row) (first : Bool) : Nat → Solver
  | 0, _, _, _, f => (none, f)
  | n + 1, w, d, G, f =>
    match (if first then (none, f) else solve rows w d L.direct f) with
    | (some l, f) => (some l, f)
    | (none, f) =>
      let e := makePlan L rows w d G
      let (f, x) := easyRay rows e.ws w d 24 f 1000 #[]
      match zeroSet x e.ws ⟨0, 0, 0⟩ with
      | none => (none, f)
      | some z => if d < 2 || x.size ≠ 37 || z == w || w.c != 0 then (none, f) else
        let (c, k) := settle z e.chain [z]
        e.run (list L rows false n) 1000000000 (e.record x [⟨c, k, z, 0, 1, x⟩] (Walk.empty rows.size)) f

end NineSites.Topo
