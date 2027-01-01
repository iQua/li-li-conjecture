import ReplayCPU
set_option autoImplicit false
set_option maxRecDepth 32768
namespace NineSites.Replay.Erase
open Topo
abbrev Step := Nat × Nat × List Block

/-- Use shorter blocks near the ends of the two most expensive lists.
The kernel checks every boundary in Joined.partitions_ok. -/
def ranges (a z width : Nat) : List Block :=
  (List.range ((z-a+width-1)/width)).map fun j =>
    (a+j*width, min z (a+(j+1)*width))

def part191 := ranges 0 106000 1000 ++ ranges 106000 123000 200 ++ ranges 123000 134562 32
def part190 := ranges 0 106000 1000 ++ ranges 106000 111924 32
def part11 := ranges 0 75050 1000
def part10 := ranges 0 41816 1000
def part9 := ranges 0 13885 1000
def part2 := ranges 0 7603 1000
def part3 := ranges 0 3110 1000
def part1 := ranges 0 420 1000

def steps : List Step := [(191, 134562, part191),
    (190, 111924, part190),
    (11, 75050, part11),
    (10, 41816, part10),
    (9, 13885, part9),
    (2, 7603, part2),
    (3, 3110, part3),
    (1, 420, part1)]

/-- The same order of pairs as in `parse`, for tangent vectors of the metric polytope. -/
def tangent (l : Array Int) : Array Int :=
  pairArray.foldl (fun a (i, j) => a.push (-(l.getD (i * (17 - i) / 2 + (j - i - 1)) 0))) #[0]

/-- Position of the tight rows in the order used by the file. -/
def positions (x : Array Int) : Array Nat := Id.run do
  let rows := (tightRows x).toArray
  let mut pos : Array Nat := #[]
  for i in [0:9] do for j in [i+1:9] do for k in [j+1:9] do
    for (b, c) in [(true, true), (true, false), (false, true), (false, false)] do
      for h : n in [0:rows.size] do
        let r := rows[n]'(Membership.get_elem_helper h rfl)
        if r.p == entry i j && r.q == entry i k && r.s == entry j k && r.b == b && r.c == c then
          pos := pos.push n
  return pos

/-- The rows that are not in the given set. -/
def flatOf (pos : Array Nat) (a b c : Nat) : Mask := Id.run do
  let mut m : Mask := ⟨0, 0, 0⟩
  for h : i in [0:pos.size] do
    let w := if i < 64 then a else if i < 128 then b else c
    if !w.testBit (i % 64) then
      m := m.set (pos[i]'(Membership.get_elem_helper h rfl))
  return m


structure Part where
  copies : Data
  facets : Array Mask
  witness : Mask → Array Int

def build (x : Array Int) (lines : String) : Part := Id.run do
  let L := orbit x
  if lines.isEmpty then return ⟨L,#[],fun _ => #[]⟩
  let pos := positions x
  let mut flats : Array Mask := #[]
  let mut ys : Std.HashMap Mask (Array Int) := ∅
  for l in lines.splitOn "\n" do
    let w := (l.splitOn " ").toArray
    let n := fun i => (w.getD i "").toNat!
    if w.getD 0 "" == "X" then flats := flats.push (flatOf pos (n 3) (n 4) (n 5))
    if w.getD 0 "" == "Y" then
      ys := ys.insert (flatOf pos (n 1) (n 2) (n 3))
        (tangent ((w.extract 4 40).map String.toInt!))
  let F := (order flats.toList).reverse.toArray
  let rows := tightRows x
  let near : Std.HashMap Mask (Array Int) := L.foldl (fun t a =>
    let m := zeros a rows 0 ⟨0, 0, 0⟩
    if ys.contains m then t.insert m a else t) ∅
  let wit := fun m => match near[m]?, ys[m]? with
    | some a, some y =>
      let N : Int := 1 + 4 * y.foldl (fun s v => max s v.natAbs) 0
      Array.ofFn fun i : Fin 37 => N * (x.getD i 0 + a.getD i 0) + y.getD i 0
    | _, _ => #[]
  return ⟨L,F,wit⟩

def pieces (d : Data) (f : Nat → String) : Nat → Part :=
  let jobs := removedIds.map fun i =>
    (i, Task.spawn fun _ => build (d.getD i #[]) (f i))
  let out := jobs.map fun (i,t) => (i,t.get)
  fun i => (out.lookup i).getD ⟨#[],#[],fun _ => #[]⟩

def block (x : Array Int) (l : List Mask) (r : Block) : Bool :=
  partsOk (rowVecs (tightRows x)) (r.2 - r.1) (l.drop r.1)

def prior (rs : List Step) := rs.map Prod.fst ++ [0]

def test (d : Data) (w : Nat → Part) : List Step → Bool
  | [] => isOrbit (d.getD 0 #[]) (w 0).copies
  | (u,n,bs) :: rs =>
      let x := d.getD u #[]
      let L := (w u).copies
      let F := (w u).facets
      let localTests := Task.spawn fun _ => isOrbit x L &&
        stepOk x ((prior rs).map fun i => (w i).copies) L F (w u).witness
      let fac := Task.spawn fun _ => F.size == n && allPar bs (block x F.toList)
      let next := test d w rs
      localTests.get && fac.get && next

end NineSites.Replay.Erase
