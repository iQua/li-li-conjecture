import ReplayCPU
namespace NineSites.Replay
open Topo Checker
set_option autoImplicit false

/-- Each price is encoded as 36 consecutive one-byte entries. -/
def price (b : ByteArray) (k : Nat) : Table :=
  expand ((Array.range 36).map fun i => (b.get! (36*k+i)).toNat - 40)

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
    let (_, q) := invariants (price b k)
    next := next.push (head.getD (slot q) 0)
    head := head.setIfInBounds (slot q) (k + 1)
    key := key.push q
  return ⟨head, next, key⟩

partial def Index.search (A : Index) (b : ByteArray) (d g : Array Nat) (q n : Nat) :
    Option (Nat × Array Nat) :=
  if n = 0 then none else
  let k := n - 1
  if A.key.getD k 0 = q then
    let e := price b k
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

def sections (a n width : Nat) : List Block :=
  (List.range ((n-a+width-1)/width)).map fun j =>
    (a+j*width, min n (a+(j+1)*width))

def checkPoints (d : Data) (b : ByteArray) : Bool :=
  let t := Index.build b 7254925
  b.size == 7254925 * 36 &&
    allPar (sections 0 1056368 1200) (fun r => inBlock r fun i =>
      pointOk (price b) 7254925 (t.find b) (d.getD i #[]))

end NineSites.Replay
