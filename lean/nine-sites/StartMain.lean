import NineSites.Start
open NineSites.Topo

/-!
# Command line program: the first point and a point outside the removed orbits

`ninestart FILE I` runs `startOk` for the point `I` and prints the number of points. It also reads
the file in the two ways used by `ninevisit`, `nineextract` and by `nineremove` and compares the
results.
-/

/-- The reader of `ninevisit` and `nineextract`. -/
def parse (s : String) : Array Int := Id.run do
  let mut l : Array Int := #[]
  let mut n : Nat := 0
  let mut on := false
  for c in s.toList do
    if c.isDigit then
      n := 10 * n + (c.toNat - 48)
      on := true
    else if on then
      l := l.push n
      n := 0
      on := false
  if on then l := l.push n
  let d := l.getD 37 0
  let mut x := Array.replicate 37 (0 : Int)
  x := x.set! 0 d
  let mut p := 1
  for i in [0:9] do for j in [i+1:9] do
    x := x.set! (entry i j) (d - 2 * l.getD p 0)
    p := p + 1
  let g := gcdFrom x x.size 0
  return x.map (· / (g : Int))

/-- The reader of `nineremove`. -/
def parseRemove (s : String) : Array Int :=
  let l := ((s.splitOn " ").filterMap String.toInt?).toArray
  let D := l.getD 37 0
  let x := pairArray.foldl (fun a (i, j) =>
    a.push (D - 2 * l.getD (1 + (i * (17 - i) / 2 + (j - i - 1))) 0)) #[D]
  let g := gcdFrom x x.size 0
  if g = 0 then x else x.map (· / g)

def main (args : List String) : IO UInt32 := do
  let [file, i] := args | return 2
  let lines ← IO.FS.lines file
  let rows := lines.extract 2 lines.size
  let data := rows.map parse
  let same := (rows.toList.zip data.toList).all fun (s, x) => parseRemove s == x
  let ok := startOk data i.toNat!
  IO.println s!"points {data.size} start {ok} readers {same}"
  return if ok && same then 0 else 1
