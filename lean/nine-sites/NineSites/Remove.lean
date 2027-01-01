import NineSites.Rank

set_option autoImplicit false

/-!
# Checks for the removal of an orbit

Core Lean only. `orbit` lists all relabelings of a point and `isOrbit` checks such a list.
`clears` proves vanishing homology by removing facets one after another and dropping facets of low
rank.
-/
namespace NineSites.Topo

/-! ### Orbits -/

def moves : List Signed :=
  ⟨Array.range 9, (Array.replicate 9 false).set! 0 true⟩ ::
    (List.range 8).map fun i =>
      ⟨(Array.range 9).map fun j => if j = i then i + 1 else if j = i + 1 then i else j,
        Array.replicate 9 false⟩

/-- All relabelings of a point. Not trusted. -/
def orbit (z : Array Int) : Array (Array Int) := Id.run do
  let mut seen : Std.HashSet (Array Int) := {z}
  let mut all := #[z]
  let mut n := 0
  while n < all.size do
    let x := all.getD n #[]
    n := n + 1
    for g in moves do
      let y := pulled x g
      if !seen.contains y then
        seen := seen.insert y
        all := all.push y
  return all

/-- Every point is moved into the set of earlier points by some generator. -/
def reached (S : Std.HashSet (Array Int)) : List (Array Int) → Bool
  | [] => true
  | x :: l => moves.any (fun g => S.contains (pulled x g)) && reached (S.insert x) l

/-- `L` starts with `z`, is closed under relabelings and contains nothing else. -/
def isOrbit (z : Array Int) (L : Array (Array Int)) : Bool :=
  let S := L.foldl (fun S x => S.insert x) (∅ : Std.HashSet (Array Int))
  S.contains z && (L.all fun x => moves.all fun g => S.contains (pulled x g)) &&
    match L.toList with
    | [] => false
    | x :: l => x == z && reached ((∅ : Std.HashSet (Array Int)).insert z) l

/-- The zero sets of the points in `L` among some rows. -/
def traces (rows : List Row) (L : Array (Array Int)) (S : Std.HashSet Mask) : Std.HashSet Mask :=
  L.foldl (fun S x => S.insert (zeros x rows 0 ⟨0, 0, 0⟩)) S

/-! ### Homology -/

/-- The intersections with `x` that have at least `k` elements. -/
def links (x : Mask) (k : Nat) (l : List Mask) : List Mask :=
  l.filterMap fun y => let z := x.inter y; if k ≤ z.count then some z else none

/-- Remove the facets one after another. `f` treats the links. -/
def peel (f : List Mask → Bool) (k : Nat) : List Mask → Bool
  | [] => true
  | x :: l => if l.length < k then true else f (links x (k - 1) l) && peel f k l

/-- Distribute sets by their size. -/
def buckets : List Mask → Array (List Mask) → Array (List Mask)
  | [], A => A
  | m :: l, A => buckets l (A.modify m.count (m :: ·))

/-- Larger sets first. -/
def byCount (l : List Mask) : List Mask :=
  (buckets l (Array.replicate 193 [])).toList.foldl (fun acc b => b ++ acc) []

/-- The sets with at least `k` elements that are not contained in an earlier one. -/
def maxima (k : Nat) : List Mask → Array Mask → Array Mask
  | [], kept => kept
  | z :: l, kept =>
    if z.count < k then maxima k l kept
    else if kept.any (z.sub ·) then maxima k l kept
    else maxima k l (kept.push z)

def clears (vs : Array (Array Int)) : Nat → List Mask → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, l, k =>
    if k = 0 then false else
    if l.length ≤ k then true else
    let fs := (maxima k (byCount l) #[]).toList.reverse
    if fs.length ≤ k then true else
    let core := meetAll fs (~~~0) (~~~0) (~~~0)
    if core.a != 0 || core.b != 0 || core.c != 0 then true else
    if fs.length ≤ 150 && proveIn 1000 fs k 3000000 != 0 then true else
    let gs := fs.filter fun m => !lowRank vs m k
    if gs.length ≤ k then true else
    if gs.length ≤ 150 && gs.length < fs.length && proveIn 1000 gs k 3000000 != 0 then true else
    peel (fun l => clears vs fuel l (k - 1)) k gs

/-! ### One orbit -/

/-- The rows that vanish at a point. -/
def tightRows (x : Array Int) : List Row :=
  ((codes.filter fun q => ev x q.row == 0).toArray.map Code.row).toList

def rowVecs (rows : List Row) : Array (Array Int) := (rows.map Row.vec).toArray

def setOf (l : List Mask) : Std.HashSet Mask := l.foldl (fun S x => S.insert x) ∅

/-- The trace is contained in a facet from `F` or does not matter. -/
def covered (vs : Array (Array Int)) (all : Mask) (F : Array Mask) (FS : Std.HashSet Mask)
    (T : Mask) : Bool :=
  T == all || T.count < 34 || FS.contains T || lowRank vs T 34 || F.any (T.sub ·)

/-- `p` lies in the relative interior of a polygon that contains the point `x` and a neighbor with
trace `T`, and no other marked point. -/
def polygon (x : Array Int) (rows : List Row) (vs : Array (Array Int)) (F : Array Mask)
    (S : Std.HashSet Mask) (T : Mask) (p : Array Int) : Bool :=
  let m := zeros p rows 0 ⟨0, 0, 0⟩
  (codes.all fun q => let v := ev p q.row; 0 < v || (v == 0 && ev x q.row == 0)) &&
    m.sub T && m != T && 34 ≤ m.count && highRank vs m 34 && !S.contains m &&
    F.all fun n => !m.sub n || n == T

/-- The tests for one orbit, except homology. `Ls` contains the marked orbits, `L` is the new one.
-/
def stepOk (x : Array Int) (Ls : List (Array (Array Int))) (L : Array (Array Int))
    (F : Array Mask) (wit : Mask → Array Int) : Bool :=
  let rows := tightRows x
  let vs := rowVecs rows
  let all := firstMask rows.length
  let S := (L :: Ls).foldl (fun S L => traces rows L S) ∅
  let FS := setOf F.toList
  isPoint x && rows.length ≤ 192 && highRank vs all 36 &&
    (F.all fun m => S.contains m && m != all) &&
    S.toList.all (covered vs all F FS) &&
    (traces rows L ∅).toList.all fun T =>
      T == all || T.count < 35 || lowRank vs T 35 || polygon x rows vs F S T (wit T)

/-- The homology test for the facet with index `i`. -/
def partOk (x : Array Int) (F : Array Mask) (i : Nat) : Bool :=
  clears (rowVecs (tightRows x)) 60 (links (F.getD i default) 33 (F.toList.drop (i + 1))) 33

/-- The homology test for the first `n` facets in a list. -/
def partsOk (vs : Array (Array Int)) : Nat → List Mask → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, m :: l => clears vs 60 (links m 33 l) 33 && partsOk vs n l

end NineSites.Topo
