import NineSites.GeneralChecker

/-!
Native driver for the general certificates: `ninegeneral certificates.txt`.
The input is produced by `tools/general_to_text.py`. Each certificate is one line
`scale d_1 … d_36 rows`, where the rows keep the bit masks of the certificate files. The masks are
expanded here into explicit sets. None of this code is trusted for soundness beyond what
`checkGeneral` re-examines: it builds the certificate passed to `checkGeneral`.
-/
open NineSites.Checker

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

/-- Lines `scale d_1 … d_36 mask weight mask weight …`. -/
def signedMain (file : String) : IO UInt32 := do
  let mut n := 0
  for line in ← IO.FS.lines file do
    let xs := (line.splitOn " ").filterMap (·.toInt?) |>.toArray
    let cuts := (List.range ((xs.size - 37) / 2)).map fun i => (xs[37 + 2 * i]!.toNat, xs[38 + 2 * i]!)
    if !check (expand ((xs.extract 1 37).map (·.toNat))) ⟨xs[0]!.toNat, cuts⟩ then
      throw (IO.userError s!"rejected signed certificate {n}")
    n := n + 1
  IO.println s!"accepted {n} signed certificates"
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["--signed", file] := args then return ← signedMain file
  let [file] := args | throw (IO.userError "usage")
  let h ← IO.FS.Handle.mk file .read
  let mut n := 0
  let mut rows := 0
  let mut line ← h.getLine
  while !line.isEmpty do
    let (D, c) ← parseCert line.trimAscii.toString
    if !checkGeneral D c then throw (IO.userError s!"rejected certificate {n}")
    n := n + 1
    rows := rows + c.rows.length
    line ← h.getLine
  IO.println s!"accepted {n} general certificates, {rows} rows"
  return 0
