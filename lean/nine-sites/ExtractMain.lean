import NineSites.Extract
open NineSites.Topo NineSites.Checker

/-!
# Command line program: the semimetrics at listed points

`nineextract FILE TABLES LO HI` runs `pointOk` for the points `LO ≤ i < HI` and prints a line
`F i` for every failure, then `E LO HI n` with the number `n` of points that passed. The search for
the table is not trusted.
-/

def primitive (x : Array Int) : Array Int :=
  let g := gcdFrom x x.size 0
  x.map (· / (g : Int))

/-- Read a line `incidence a₁ … a₃₆ | d`. -/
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
  return primitive x

def cut62 (z : UInt64) : Nat := (z >>> 2).toNat

/-- Invariants of the sites, and of the table. -/
def invariants (d : Array Nat) : Array Nat × Nat := Id.run do
  let mut h : Array Nat := Array.emptyWithCapacity 9
  for i in [0:9] do
    let mut s : UInt64 := 0
    for k in [0:9] do
      if k ≠ i then s := s + mix (d.getD (9 * i + k) 0).toUInt64
    h := h.push (cut62 (mix s))
  let mut g : Array Nat := Array.emptyWithCapacity 9
  let mut key : UInt64 := 0
  for i in [0:9] do
    let mut s : UInt64 := (h.getD i 0).toUInt64
    for k in [0:9] do
      if k ≠ i then s := s + mix ((d.getD (9 * i + k) 0).toUInt64 * 1000003 + (h.getD k 0).toUInt64)
    let v := cut62 (mix s)
    key := key + mix v.toUInt64
    g := g.push v
  return (g, cut62 (mix key))

partial def assign (d e : Array Nat) (g h : Array Nat) (im : Array Nat) : Option (Array Nat) :=
  let i := im.size
  if i = 9 then some im else
  (List.range 9).firstM fun j =>
    if g.getD i 0 = h.getD j 0 && !im.contains j &&
        (List.range i).all fun k => d.getD (9 * i + k) 0 == e.getD (9 * j + im.getD k 0) 0 then
      assign d e g h (im.push j)
    else none

structure Index where
  head : Array Nat
  next : Array Nat
  key : Array Nat

def slot (k : Nat) : Nat := k % 8388608

def Index.build (b : ByteArray) (n : Nat) : Index := Id.run do
  let mut head := Array.replicate 8388608 0
  let mut next := Array.emptyWithCapacity n
  let mut key := Array.emptyWithCapacity n
  for k in [0:n] do
    let (_, q) := invariants (tableAt b k)
    next := next.push (head.getD (slot q) 0)
    head := head.setIfInBounds (slot q) (k + 1)
    key := key.push q
  return ⟨head, next, key⟩

partial def Index.search (A : Index) (b : ByteArray) (d g : Array Nat) (q n : Nat) :
    Option (Nat × Array Nat) :=
  if n = 0 then none else
  let k := n - 1
  if A.key.getD k 0 = q then
    let e := tableAt b k
    match assign d e g (invariants e).1 #[] with
    | some s => some (k, s)
    | none => A.search b d g q (A.next.getD k 0)
  else A.search b d g q (A.next.getD k 0)

def Index.find (A : Index) (b : ByteArray) (v : Array Int) : Option Copy :=
  let c := v.foldl (fun c z => Nat.gcd c z.natAbs) 0
  let d := (Array.range 81).map fun p =>
    if p / 9 = p % 9 then 0 else (v.getD (place (p / 9) (p % 9) - 1) 0).toNat / c
  let (g, q) := invariants d
  match A.search b d g q (A.head.getD (slot q) 0) with
  | some (k, s) => some ⟨k, ⟨s, Array.replicate 9 false⟩, 1, c⟩
  | none => none

def main (args : List String) : IO UInt32 := do
  let [file, tables, lo, hi] := args | return 2
  let lo := lo.toNat!
  let hi := hi.toNat!
  let lines ← IO.FS.lines file
  let b ← IO.FS.readBinFile tables
  let n := b.size / 36
  let A := Index.build b n
  if A.key.size ≠ n then return 3
  let mut good := 0
  for i in [lo:hi] do
    if pointOk (tableAt b) n (A.find b) (parse (lines.getD (i + 2) "")) then good := good + 1
    else IO.println s!"F {i}"
  IO.println s!"E {lo} {hi} {good}"
  return 0
