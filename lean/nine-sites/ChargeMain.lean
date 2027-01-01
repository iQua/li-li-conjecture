import NineSites.Loss.ChargeChecker

/-!
Native driver for the constant two. It accepts the same files as `ninecheck` and `ninegeneral`.

* `ninecharge prices.bin payments.bin start end rest.bin` for the signed payment streams,
* `ninecharge --signed file` for the other signed certificates,
* `ninecharge --general file` for the general certificates.

Besides the certificate it checks the charge, by `checkSharp` and `checkGeneralSharp`. It prints the
largest ratio of the charge and the total length of the maximal pairs. Nothing else in this file is
trusted: it builds the certificates.
-/
open NineSites.Checker

structure Reader where
  data : ByteArray
  pos : Nat := 0

abbrev R := StateT Reader IO

def byte : R Nat := do
  let r ← get
  if h : r.pos < r.data.size then
    set { r with pos := r.pos + 1 }
    return (r.data[r.pos]).toNat
  else throw (IO.userError "short read")

partial def natural (shift : Nat := 0) (acc : Nat := 0) : R Nat := do
  let b ← byte
  let acc := acc + ((b % 128) <<< shift)
  if b < 128 then return acc else natural (shift + 7) acc

def readCert : R (Option Cert) := do
  let n ← byte
  if n == 0 then return none
  let scale ← natural
  let mut cuts := []
  for _ in [0:n] do
    let m ← byte
    let u ← natural
    let w : Int := if u % 2 == 1 then -(u / 2 : Nat) else (u / 2 : Nat)
    cuts := (m, w) :: cuts
  return some ⟨scale, cuts.reverse⟩

/-! ### The general certificates, as in `ninegeneral` -/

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

def site (n : Nat) : IO (Fin 9) :=
  if h : n < 9 then pure ⟨n, h⟩ else throw (IO.userError "site")

def parseCert (line : String) : IO (Table × GenCert) := do
  let xs := (line.splitOn " ").filterMap (·.toInt?) |>.toArray
  if xs.size < 38 then throw (IO.userError "short line")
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
  while i < xs.size do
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
    | _ => throw (IO.userError "row type")
  return (D, ⟨scale, isometries D, rs.toList⟩)

/-! ### The program -/

/-- The larger of two fractions. -/
def worse (a b : Nat × Nat) : Nat × Nat := if a.1 * b.2 < b.1 * a.2 then b else a

/-- The charge as a multiple of the total length of the maximal pairs, each counted once. -/
def ratio (D : Table) (charge scale : Nat) : Nat × Nat := (2 * charge, scale * span D 511)

def lowest (x : Nat × Nat) : String :=
  let g := max 1 (Nat.gcd x.1 x.2)
  s!"{x.1 / g}/{x.2 / g}"

def signedFile (file : String) : IO UInt32 := do
  let mut n := 0
  let mut top := (0, 1)
  for line in ← IO.FS.lines file do
    let xs := (line.splitOn " ").filterMap (·.toInt?) |>.toArray
    let cuts := (List.range ((xs.size - 37) / 2)).map fun i => (xs[37 + 2 * i]!.toNat, xs[38 + 2 * i]!)
    let D := expand ((xs.extract 1 37).map (·.toNat))
    let c : Cert := ⟨xs[0]!.toNat, cuts⟩
    if !checkSharp D c then throw (IO.userError s!"rejected signed certificate {n}")
    top := worse top (ratio D (2 * posWeight c.cuts) c.scale)
    n := n + 1
  IO.println s!"signed certificates accepted {n} largest ratio {lowest top}"
  return 0

def generalFile (file : String) : IO UInt32 := do
  let h ← IO.FS.Handle.mk file .read
  let mut n := 0
  let mut top := (0, 1)
  let mut line ← h.getLine
  while !line.isEmpty do
    let (D, c) ← parseCert line.trimAscii.toString
    if !checkGeneralSharp D c then throw (IO.userError s!"rejected certificate {n}")
    top := worse top (ratio D (allCost (pairMask (isPrim D)) c.rows) c.scale)
    n := n + 1
    line ← h.getLine
  IO.println s!"general certificates accepted {n} largest ratio {lowest top}"
  return 0

def stream (prices pays : String) (a b : Nat) (rest : String) : IO UInt32 := do
  let pay ← IO.FS.readBinFile pays
  let hp ← IO.FS.Handle.mk prices .read
  let out ← IO.FS.Handle.mk rest .write
  -- skip to the first price
  let mut skip := 36 * a
  while skip > 0 do
    let got ← hp.read (min skip 67108864).toUSize
    if got.size == 0 then throw (IO.userError "short prices")
    skip := skip - got.size
  let mut rd : Reader := ⟨pay, 0⟩
  let mut good := 0
  let mut left := 0
  let mut top := (0, 1)
  for i in [a:b] do
    let mut key ← hp.read 36
    while key.size < 36 do
      let more ← hp.read (36 - key.size).toUSize
      if more.size == 0 then throw (IO.userError "short prices")
      key := key ++ more
    let (c, rd') ← readCert.run rd
    rd := rd'
    match c with
    | none => out.write key; left := left + 1
    | some c =>
      let D := expand (key.data.map (·.toNat))
      if checkSharp D c then
        good := good + 1
        top := worse top (ratio D (2 * posWeight c.cuts) c.scale)
      else throw (IO.userError s!"rejected price {i}")
  if rd.pos != rd.data.size then throw (IO.userError "trailing payments")
  IO.println s!"Range {a} {b} accepted {good} left {left} largest ratio {lowest top}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--signed", file] => signedFile file
  | ["--general", file] => generalFile file
  | [prices, pays, a, b, rest] =>
    let some a := a.toNat? | throw (IO.userError "start")
    let some b := b.toNat? | throw (IO.userError "end")
    stream prices pays a b rest
  | _ => throw (IO.userError "usage")
