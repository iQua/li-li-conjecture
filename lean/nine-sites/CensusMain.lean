import NineSites.Census
open NineSites.Topo

/-!
# Command line program: the vertices and the extreme rays

`ninecensus FILE distinct` runs `distinct` on the whole list and prints the number of points.
`ninecensus FILE LO HI STEP` runs `part` on blocks of `STEP` points and prints a line `C LO HI u v`
for each block: the number of vertices in the orbits of the points `LO ≤ i < HI`, and the number of
these vertices that are joined to the cut with all signs equal.
-/

/-- The reader of `ninestart`, `ninevisit` and `nineextract`. -/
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

def main (args : List String) : IO UInt32 := do
  match args with
  | [file, "distinct"] =>
    let lines ← IO.FS.lines file
    let data := (lines.extract 2 lines.size).map parse
    let ok := distinct data
    IO.println s!"points {data.size} distinct {ok}"
    return if ok then 0 else 1
  | [file, lo, hi, step] =>
    let lines ← IO.FS.lines file
    let data := (lines.extract 2 lines.size)
    let hi := min hi.toNat! data.size
    let step := max 1 step.toNat!
    let mut a := lo.toNat!
    while a < hi do
      let b := min hi (a + step)
      let block := (data.extract a b).map parse
      match part block 0 block.size with
      | some (u, v) => IO.println s!"C {a} {b} {u} {v}"
      | none => IO.println s!"F {a} {b}"; return 1
      (← IO.getStdout).flush
      a := b
    return 0
  | _ => return 2
