import KeySearch
/-!
Readers for the certificates. The lookup key, parser and all offsets
are outside the mathematical argument. Both certificate types are always
rechecked on the table at the primary index.
-/
namespace NineSites.Replay.Pay
open Checker
set_option autoImplicit false
/-- Unordered pairs in lexicographic order. -/
def pairs : Array (Fin 9 × Fin 9) := Id.run do
  let mut a := #[]
  for i in fin9 do
    for j in fin9 do
      if i.val < j.val then a := a.push (i, j)
  return a

def both (i j : Fin 9) : Nat := (1 <<< (9 * i.val + j.val)) ||| (1 <<< (9 * j.val + i.val))

/-- Expand a mask over a list of unordered pairs. -/
def select (ground : Array (Fin 9 × Fin 9)) (m : Nat) : Nat := Id.run do
  let mut s := 0
  for k in [0:ground.size] do
    if m.testBit k then
      let (i, j) := ground[k]!
      s := s ||| both i j
  return s

/-- Enough components of `F` to separate or isolate every pair of `U`. -/
def components (F U : Nat) : List Nat := Id.run do
  let mut out := #[]
  let mut seen := 0
  let mut left := U
  for v in fin9 do
    if !mem seen v && left != 0 then
      let mut T := 1 <<< v.val
      for _ in [0:9] do
        for i in fin9 do
          if mem T i then T := T ||| ((F >>> (9 * i.val)) &&& 511)
      seen := seen ||| T
      left := left &&& sq (511 ^^^ T)
      out := out.push T
  return out.toList

/-- All isometries of the table. -/
partial def isometries (D : Table) : Array Perm :=
  go 0 #[] #[]
where
  go (n : Nat) (p : Perm) (acc : Array Perm) : Array Perm :=
    if n == 9 then acc.push p else
    fin9.foldl (fun acc j =>
      if p.contains j then acc
      else if (List.range n).all (fun k => D.getD (9 * n + k) 0 == D.getD (9 * j.val + (p.getD k 0).val) 0)
      then go (n + 1) (p.push j) acc else acc) acc

def site (n : Nat) : Option (Fin 9) :=
  if h : n < 9 then pure ⟨n, h⟩ else none

def parseCert (line : String) : Option (Table × GenCert) := do
  let xs := (line.splitOn " ").filterMap (·.toInt?) |>.toArray
  if xs.size < 38 then failure
  let scale := xs[0]!.toNat
  let D := expand ((xs.extract 1 37).map (·.toNat))
  let E := pairs.filter fun (i, j) => isPrim D i j
  let P := pairs.filter fun (i, j) => isMax D i j
  let L := pairMask (isPrim D)
  let comps (F U : Nat) := if F == L then [] else components F U
  let state (m : Int) : Nat × Nat :=
    let m := m.toNat
    (select E (m % (1 <<< E.size)), select P (m >>> E.size))
  let M := pairMask (isMax D)
  let mut rs : Array Row := #[]
  let mut i := 37
  for _ in [37:xs.size] do
    if xs.size ≤ i then break
    let k := xs[i]!
    match xs[i + 1]! with
    | 0 => -- qord x y w h u g
      let x ← site xs[i + 2]!.toNat
      let y ← site xs[i + 3]!.toNat
      let W := xs[i + 4]!.toNat
      let W' := xs[i + 6]!.toNat
      rs := rs.push (.qord k.toNat x y W (select P xs[i + 5]!.toNat &&& rows W) W'
        (select P xs[i + 7]!.toNat &&& rows W'))
      i := i + 8
    | 1 => -- qsum w h sign
      let W := xs[i + 2]!.toNat
      let U := select P xs[i + 3]!.toNat &&& rows W
      rs := rs.push (.qsum (k * xs[i + 4]!) W U (comps (L &&& sq W) U))
      i := i + 5
    | 2 => -- budget e
      let (x, y) := E[xs[i + 2]!.toNat]!
      let W := 511 ^^^ (1 <<< y.val)
      let W' := 511 ^^^ (1 <<< x.val)
      rs := rs.push (.budget k.toNat x y W (M &&& rows W) W' (M &&& rows W'))
      i := i + 3
    | 3 => -- sub state u v
      let s := xs[i + 2]!.toNat
      let u := xs[i + 3]!.toNat
      let v := xs[i + 4]!.toNat
      let (F, U) := state (s ^^^ u : Nat)
      let (F', U') := state (s ^^^ v : Nat)
      rs := rs.push (.sub k.toNat F U F' U' (comps (F ||| F') (U ||| U')) (comps (F &&& F') (U &&& U'))
        (comps F U) (comps F' U'))
      -- overlapping deletions also need monotonicity
      if u &&& v != 0 then
        let (G, T) := state (s : Nat)
        rs := rs.push (.mon k.toNat (F ||| F') (U ||| U') G T (comps G T) (comps (F ||| F') (U ||| U')))
      i := i + 5
    | 4 => -- mon state u
      let s := xs[i + 2]!.toNat
      let u := xs[i + 3]!.toNat
      let (F, U) := state (s ^^^ u : Nat)
      let (F', U') := state (s : Nat)
      rs := rs.push (.mon k.toNat F U F' U' (comps F' U') (comps F U))
      i := i + 4
    | _ => failure
  return (D, ⟨scale, isometries D, rs.toList⟩)


abbrev Offer := Sum Cert GenCert
abbrev Extras := Std.HashMap Table (Bool × String)

def collect (general signed : String) : Extras := Id.run do
  let mut m : Extras := ∅
  for (src,common) in [(general,true),(signed,false)] do
    for l in src.splitOn "\n" do
      if l.isEmpty then continue
      let xs := ((l.splitOn " ").take 37).filterMap (·.toNat?)
      let d := expand (xs.drop 1).toArray
      m := m.insert d (common,l)
  return m

def extra (m : Extras) (d : Table) : Option Offer := do
  let (gen,line) ← m[d]?
  if gen then
    let (_,c) ← parseCert line
    return .inr c
  let xs := ((line.splitOn " ").filterMap String.toInt?).toArray
  if xs.size < 37 then failure
  let cuts := (List.range ((xs.size-37)/2)).map fun i => (xs[37+2*i]!.toNat, xs[38+2*i]!)
  return .inl ⟨xs[0]!.toNat,cuts⟩

def offset (raw : ByteArray) (j : Nat) : Nat := Id.run do
  let mut n := 0
  for k in [0:5] do
    n := n + (((raw.get! (5*j+k)).toNat - 40) <<< (k*6))
  return n

structure Reader where
  data : ByteArray
  pos : Nat

abbrev R := StateT Reader Option

@[inline] def byte : R Nat := do
  let r ← get
  if r.pos + 1 >= r.data.size then failure
  let x := (r.data.get! r.pos).toNat-65
  let y := (r.data.get! (r.pos+1)).toNat-65
  if x>15 || y>15 then failure
  set {r with pos := r.pos+2}
  return x*16+y

def natural : Nat → Nat → Nat → R Nat
  | 0, _, _ => failure
  | n+1, shift, acc => do
    let b ← byte
    let acc := acc + ((b % 128) <<< shift)
    if b < 128 then return acc else natural n (shift+7) acc

def readCert : R (Option Cert) := do
  let n ← byte
  if n == 0 then return none
  let scale ← natural 1024 0 0
  let mut cuts := []
  for _ in [0:n] do
    let m ← byte
    let u ← natural 1024 0 0
    let w : Int := if u % 2 == 1 then -(u / 2 : Nat) else (u / 2 : Nat)
    cuts := (m,w) :: cuts
  return some ⟨scale, cuts.reverse⟩

def propose (m : Extras) (raw : ByteArray) (lo hi : Nat) (i : Nat) (t : Table) : Option Offer := do
  let addr := 5*(hi-lo) + 2*offset raw (i-lo)
  let (c,_) ← readCert.run ⟨raw,addr⟩
  match c with
  | some c => return .inl c
  | none => extra m t

def valid (d : Table) : Option Offer → Bool
  | none => false
  | some (.inl c) => check d c
  | some (.inr c) => checkGeneral d c

def region (b : ByteArray) (lo hi : Nat) (raw : ByteArray) (general signed : String) : Bool :=
  let m := collect general signed
  allPar (sections lo hi 1700) (fun r => inBlock r fun i =>
    let d := price b i
    valid d (propose m raw lo hi i d))

end NineSites.Replay.Pay
