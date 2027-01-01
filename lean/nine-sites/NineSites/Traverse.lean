import NineSites.Frame
import Std.Data.HashSet

set_option autoImplicit false

/-!
# Enumerating rays up to symmetry

Core Lean only. `enum` lists the rays of the cone given by a set of rows, up to a group of row
permutations. It inserts the rows one by one when this is cheap. Otherwise it walks from ray to
ray, solves the tangent cone at each visited ray by recursion, and may stop when the homology
test applies to the zero sets of the rays not visited yet.
-/
namespace NineSites.Topo

instance : Hashable Mask := ⟨fun m => mix (m.a + mix (m.b + mix m.c))⟩

/-! ### The homology test with a budget -/

/-- `prove` with a bound on the work. The answer is the remaining budget, `0` means failure. -/
def proveIn : Nat → List Mask → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, faces, k, w =>
    if k = 0 then 0
    else if faces.length ≤ k then w
    else
      let n := faces.length
      if w ≤ n * n / 4 + 200 * n then 0 else
      let w := w - (n * n / 4 + 200 * n)
      let fs := dedupe k (order faces) []
      if fs.length ≤ k then w
      else
        let core := meetAll fs (~~~0) (~~~0) (~~~0)
        if core.a != 0 || core.b != 0 || core.c != 0 then w
        else
          let s := scan fs (joinAll fs 0 0 0) 192 ⟨full, [], 0, fs.length + 1, 0⟩
          if s.occ + 1 ≤ k && occLe fs (k - 1) 192 then w
          else match s.pairs with
          | [] =>
            if 192 ≤ s.rare then 0 else
            let w := proveIn fuel ((fs.filter (·.has s.rare)).map (·.inter (Mask.but s.rare)))
              (k - 1) w
            if w = 0 then 0 else proveIn fuel (fs.map (·.inter (Mask.but s.rare))) k w
          | _ :: _ =>
            match dropAll fs s.pairs.reverse full with
            | some keep => proveIn fuel (fs.map (·.inter keep)) k w
            | none => 0

/-! ### Row permutations -/

/-- A row permutation, tabulated on bytes. -/
structure Sym where
  tab : Array Nat
  bytes : Array Mask
deriving Inhabited

def Mask.join (m n : Mask) : Mask := ⟨m.a ||| n.a, m.b ||| n.b, m.c ||| n.c⟩

def byteImage (tab : Array Nat) (i b : Nat) : Nat → Mask
  | 0 => ⟨0, 0, 0⟩
  | j + 1 => let m := byteImage tab i b j
    if b.testBit j then m.set (tab.getD (8 * i + j) (8 * i + j)) else m

def Sym.make (tab : Array Nat) : Sym :=
  ⟨tab, Array.ofFn fun p : Fin 6144 => byteImage tab (p.val / 256) (p.val % 256) 8⟩

@[inline] def Sym.at (g : Sym) (i : Nat) (w s : UInt64) : Mask :=
  g.bytes.getD (256 * i + ((w >>> s) &&& 255).toNat) ⟨0, 0, 0⟩

def Sym.word (g : Sym) (i : Nat) (w : UInt64) : Mask :=
  if w == 0 then ⟨0, 0, 0⟩ else
  ((((g.at i w 0).join (g.at (i + 1) w 8)).join ((g.at (i + 2) w 16).join (g.at (i + 3) w 24))).join
  (((g.at (i + 4) w 32).join (g.at (i + 5) w 40)).join
    ((g.at (i + 6) w 48).join (g.at (i + 7) w 56))))

def Sym.act (g : Sym) (m : Mask) : Mask :=
  ((g.word 0 m.a).join (g.word 8 m.b)).join (g.word 16 m.c)

/-- The row that takes the place of `p`. -/
def Sym.row (g : Sym) (p : Nat) : Nat := g.tab.getD p p

/-- The table is a permutation of the 192 rows. -/
def Sym.ok (g : Sym) : Bool :=
  (List.range 192).all (fun p => decide (g.row p < 192)) &&
    (List.range 192).all fun q => (List.range 192).any fun p => g.row p == q

@[inline] def Mask.lt (m n : Mask) : Bool :=
  m.a < n.a || (m.a == n.a && (m.b < n.b || (m.b == n.b && m.c < n.c)))

/-- The least image and the number of elements that reach it. -/
def canon (G : List Sym) (m : Mask) : Mask × Nat :=
  G.foldl (fun (b, k) g => let n := g.act m; if n.lt b then (n, 1) else if n == b then (b, k + 1)
    else (b, k)) (m, 0)

/-! ### The walk -/

abbrev Item := Mask × Array Int

/-- The zero set of `x` in the rows of a list, if `x` is nonnegative there. -/
def zeroSet (x : Array Int) : List (Nat × Row) → Mask → Option Mask
  | [], m => some m
  | (p, r) :: l, m =>
    let v := ev x r
    if v < 0 then none else zeroSet x l (if v = 0 then m.set p else m)

/-- The least ratio of `t` to `x` on the rows where `x` is positive, and the rows where it is
attained. The list has the values of `x`. -/
def ratio (t : Array Int) : List (Int × Nat × Row) → Int → Int → Mask → Int × Int × Mask
  | [], a, c, m => (a, c, m)
  | (v, p, r) :: l, a, c, m =>
    let s := ev t r
    let d := s * c - a * v
    if d < 0 then ratio t l s v ((⟨0, 0, 0⟩ : Mask).set p)
    else ratio t l a c (if d = 0 then m.set p else m)

structure St where
  known : Std.HashSet Mask
  reps : List Item
  done : Std.HashSet Mask
  stacks : Array (List (Item × Nat))
  pending : Nat
  aim : Nat
  cover : Array Nat

def St.empty (m : Nat) : St :=
  ⟨{}, [], {}, Array.replicate 256 [], 0, 2000, Array.replicate m 0⟩

structure Env where
  rows : Array Row
  ws : List (Nat × Row)
  w : Mask
  count : Nat
  d : Nat
  G : List Sym
  order : Nat
  big : Bool
  orbit : Array Mask

def Env.images (e : Env) (m : Mask) : List Mask :=
  if e.big then
    (e.G.foldl (fun (s : Std.HashSet Mask) g => s.insert (g.act m)) {m}).toList
  else (e.G.foldl (fun l g => let n := g.act m; if l.contains n then l else n :: l) [m])

def Env.closure (e : Env) (m : Mask) : Mask :=
  (bits e.rows.size e.w).foldl (fun a p => if m.has p then a else a.join (e.orbit.getD p a))
    ⟨0, 0, 0⟩

def bump (up : Bool) (n : Nat) (c : Mask) (a : Array Nat) : Array Nat :=
  (bits n c).foldl (fun a p => a.modify p fun v => if up then v + 1 else v - 1) a

/-- Record a ray that has not been seen. -/
def Env.add (e : Env) (s : St) (z : Mask) (x : Array Int) (size : Nat) (ims : List Mask) : St :=
  let ⟨known, reps, done, stacks, pending, aim, cover⟩ := s
  let k := min 127 (z.count - (e.d - 1))
  ⟨ims.foldl (·.insert ·) known, (z, x) :: reps, done,
    stacks.modify k (((z, x), size) :: ·), pending + size, aim,
    bump true e.rows.size (e.closure z) cover⟩

/-- Process a neighbor with zero set `z`. Its coordinates are computed only when it is new. -/
@[inline] def Env.note (e : Env) (s : St) (z : Mask) (y : Unit → Array Int) : St :=
  if s.known.contains z then s
  else if e.big then
    let (c, k) := canon e.G z
    if s.known.contains c then s else e.add s z (y ()) (e.order / max k 1) [c]
  else
    let l := e.images z
    e.add s z (y ()) l.length l

/-- All neighbors of `x` have been recorded after this. -/
def Env.visit (e : Env) (x : Array Int) (v : Int) (p : Nat) (r : Row)
    (xs : List (Int × Nat × Row)) : List Item → St → St
  | [], s => s
  | (z, t) :: l, s =>
    let (a, c, m) := ratio t xs (ev t r) v ((⟨0, 0, 0⟩ : Mask).set p)
    e.visit x v p r xs l (e.note s (z.join m) fun _ => join (-a) c t x)

/-- The first nonempty stack. -/
def firstStack (a : Array (List (Item × Nat))) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, k => if (a.getD k []).isEmpty then firstStack a n (k + 1) else some k

/-- Should the walk try to stop? The second value is the budget. -/
def St.ready (s : St) (e : Env) (k : Nat) : Option Nat :=
  if s.done.isEmpty then none
  else if s.pending + 2 ≤ e.d then some 1
  else if k < 6 then none
  else
    let risk := k ≥ 9
    if s.aim < s.pending && !risk then none
    else if e.ws.any fun p => s.cover.getD p.1 1 = 0 then some 1
    else if s.aim < s.pending then none
    else some (if 700 < s.pending then 1600000000 else if risk then 1200000000 else 180000000)

def Env.left (e : Env) (s : St) : List Mask :=
  s.reps.flatMap fun r => if s.done.contains r.1 then [] else e.images r.1

/-- The list contains the zero sets of all recorded rays that are not done and is closed under
the group. It does not contain all rays that are done. -/
def Env.sealed (e : Env) (s : St) (l : List Mask) : Bool :=
  let t := Std.HashSet.ofList l
  (s.reps.any fun r => s.done.contains r.1 && !t.contains r.1) &&
  (s.reps.all fun r => s.done.contains r.1 || t.contains r.1) &&
  l.all fun m => e.G.all fun g => t.contains (g.act m)

/-- A row common to all, or the homology test. -/
def Env.stops (e : Env) (s : St) (budget : Nat) : Bool :=
  let l := e.left s
  let c := meetAll l (~~~0) (~~~0) (~~~0)
  ((c.a != 0 || c.b != 0 || c.c != 0) || proveIn 100000 l (e.d - 2) budget != 0) && e.sealed s l

abbrev Solver := Mask → Nat → List Sym → Frame → Option (List Item) × Frame

def solve (rows : Array Row) (w : Mask) (d lim : Nat) (f : Frame) : Option (List Item) × Frame :=
  let f := f.fit rows w d
  let b := f.basis w
  let fm := b.foldl (fun m p => m.set p.1) (⟨0, 0, 0⟩ : Mask)
  let front := b.map fun p => (p.1, rows.getD p.1 default)
  let rest := ((bits rows.size w).filter fun p => !fm.has p).map fun p => (p, rows.getD p default)
  if front.length ≠ d || front.any (fun p => !w.has p.1 || rows.size ≤ p.1) then (none, f) else
  ((cone front rest (b.map (·.2)) lim).map (·.map fun v => (v.z, v.y)), f)

def Env.stopNow (e : Env) (s : St) (k : Nat) : Bool :=
  match s.ready e k with
  | some b => e.stops s b
  | none => false

/-- Use the answer of the direct method, or recursion with the stabilizer. -/
def Env.deep (e : Env) (rec : Solver) (z : Mask) :
    Option (List Item) × Frame → Option (List Item) × Frame
  | (some l, f) => (some l, f)
  | (none, f) => rec z (e.d - 1) (e.G.filter fun g => g.act z == z) f

def Env.run (e : Env) (rec : Solver) : Nat → St → Frame → Option (List Item) × Frame
  | 0, _, f => (none, f)
  | fuel + 1, s, f =>
    match firstStack s.stacks 256 0 with
    | none => if e.stops s 1 then (some s.reps, f) else (none, f)
    | some k =>
      let r := s.ready e k
      if e.stopNow s k then (some s.reps, f) else
      let ⟨known, reps, done, stacks, pending, aim, cover⟩ := s
      let aim := if r.isSome then pending * 85 / 100 else aim
      match stacks.getD k [] with
      | [] => (none, f)
      | ((z, x), size) :: tl =>
        let sol := solve e.rows z (e.d - 1) (if k < 128 then 320000 else 6500000) f
        let stacks := stacks.setIfInBounds k tl
        if sol.1.isNone && k < 128 then
          e.run rec fuel ⟨known, reps, done, stacks.modify (k + 128) (((z, x), size) :: ·), pending,
            aim, cover⟩ sol.2
        else
          let (ans, f) := e.deep rec z sol
          match ans with
          | some l =>
            match e.ws.filterMap fun p =>
              let v := ev x p.2; if 0 < v then some (v, p) else none with
            | (v, p, r) :: xs =>
              let ⟨known, reps, done, stacks, pending, aim, cover⟩ :=
                e.visit x v p r xs l ⟨known, reps, done, stacks, pending - size, aim,
                  bump false e.rows.size (e.closure z) cover⟩
              e.run rec fuel ⟨known, reps, done.insert z, stacks, pending, aim, cover⟩ f
            | [] => (none, f)
          | none => (none, f)

def seedRay (rows : Array Row) (ws : List (Nat × Row)) (w : Mask) (d : Nat) :
    Nat → Frame → Nat → Array Int → Frame × Array Int
  | 0, f, _, best => (f, best)
  | n + 1, f, top, best =>
    let (f, x) := f.seed rows w d (24 - n).toUInt64
    let c := match zeroSet x ws ⟨0, 0, 0⟩ with | some z => z.count | none => 0
    let (top, best) := if top < c then (c, x) else (top, best)
    if ws.length ≤ top + d + 1 then (f, best) else seedRay rows ws w d n f top best

def enum (rows : Array Row) (lim : Nat) : Nat → Solver
  | 0, _, _, _, f => (none, f)
  | n + 1, w, d, G, f =>
    let (ans, f) := if lim = 0 then (none, f) else solve rows w d lim f
    match ans with
    | some l => (some l, f)
    | none =>
      let ws := (bits rows.size w).map fun p => (p, rows.getD p default)
      let orbit := Array.ofFn fun p : Fin rows.size =>
        G.foldl (fun m g => m.set (g.tab.getD p.val p.val)) ((⟨0, 0, 0⟩ : Mask).set p.val)
      let e : Env := ⟨rows, ws, w, ws.length, d, G, G.length, 80 ≤ G.length, orbit⟩
      let (f, x) := seedRay rows ws w d 24 f 0 #[]
      match zeroSet x ws ⟨0, 0, 0⟩ with
      | none => (none, f)
      | some z => if d < 2 || x.size ≠ 37 || z == w then (none, f) else e.run (enum rows 3000000 n) 1000000000 (e.note (St.empty rows.size) z fun _ => x) f

end NineSites.Topo
