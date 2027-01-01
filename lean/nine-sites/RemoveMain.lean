import NineSites.Remove
open NineSites.Topo

/-!
# Command line program: removal of the eight orbits

`nineremove FILE U CERT orbits` runs `isOrbit` for the cut and the points up to `U` and `stepOk` for
the point with index `U`. `nineremove FILE U CERT parts LO HI` runs `partOk` for the facets
`LO ≤ i < HI`. The file `CERT` contains the maximal flats (lines `X`) and tangent vectors for the
polygons (lines `Y`). Nothing in it is trusted.
-/

/-- The order of the removals. -/
def ids : List Nat := [0, 1, 3, 2, 9, 10, 11, 190, 191]

def primitive (x : Array Int) : Array Int :=
  let g := gcdFrom x x.size 0
  if g = 0 then x else x.map (· / g)

def parse (s : String) : Array Int :=
  let l := ((s.splitOn " ").filterMap String.toInt?).toArray
  let D := l.getD 37 0
  primitive <| pairArray.foldl (fun a (i, j) =>
    a.push (D - 2 * l.getD (1 + (i * (17 - i) / 2 + (j - i - 1))) 0)) #[D]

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

def main (args : List String) : IO UInt32 := do
  let file :: u :: cert :: mode :: rest := args | return 2
  let u := u.toNat!
  let lines ← IO.FS.lines file
  let point := fun i => parse (lines.getD (i + 2) "")
  let x := point u
  let pos := positions x
  let mut flats : Array Mask := #[]
  let mut ys : Std.HashMap Mask (Array Int) := ∅
  for l in ← IO.FS.lines cert do
    let w := (l.splitOn " ").toArray
    let n := fun i => (w.getD i "").toNat!
    if w.getD 0 "" == "X" then flats := flats.push (flatOf pos (n 3) (n 4) (n 5))
    if w.getD 0 "" == "Y" then
      ys := ys.insert (flatOf pos (n 1) (n 2) (n 3))
        (tangent ((w.extract 4 40).map String.toInt!))
  let F := (order flats.toList).reverse.toArray
  let h := F.foldl (fun h m => mixHash h (hash m)) 7
  if mode == "parts" then
    let lo := rest[0]!.toNat!
    let hi := min rest[1]!.toNat! F.size
    let t0 ← IO.monoMsNow
    -- new copies of the sets, in the order in which they are used
    let G := (F.map fun m => #[m.a, m.b, m.c]).map fun w => ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0⟩
    let ok := partsOk (rowVecs (tightRows x)) (hi - lo) (G.toList.drop lo)
    IO.println s!"P {u} {lo} {hi} {ok} facets {F.size} hash {h} ms {(← IO.monoMsNow) - t0}"
  else
    let mut Ls : List (Array (Array Int)) := []
    let mut good := true
    for i in ids do
      let L := orbit (point i)
      let ok := isOrbit (point i) L
      IO.println s!"O {i} {L.size} {ok}"
      good := good && ok
      if i = u then
        -- a neighbor for every trace
        let rows := tightRows x
        let near : Std.HashMap Mask (Array Int) := L.foldl (fun t a =>
          let m := zeros a rows 0 ⟨0, 0, 0⟩
          if ys.contains m then t.insert m a else t) ∅
        let wit := fun m => match near[m]?, ys[m]? with
          | some a, some y =>
            let N : Int := 1 + 4 * y.foldl (fun s v => max s v.natAbs) 0
            Array.ofFn fun i : Fin 37 => N * (x.getD i 0 + a.getD i 0) + y.getD i 0
          | _, _ => #[]
        let t0 ← IO.monoMsNow
        let ok := stepOk x Ls L F wit
        IO.println s!"S {u} {ok} facets {F.size} hash {h} ms {(← IO.monoMsNow) - t0}"
        return if good && ok then 0 else 1
      Ls := L :: Ls
  return 0
