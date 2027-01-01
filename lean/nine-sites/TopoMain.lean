import NineSites.TopoChecker

/-!
`ninetopo file [from] [to]` checks the stopping certificates (lines `P` and `Q`) recorded by the
recursive traversal: the complements of the supports generate a complex without homology.
-/
open NineSites.Topo

def readMask (words : Nat) (xs : List String) : Option (Mask × List String) :=
  let get (s : String) : Option UInt64 := s.toNat?.map (·.toUInt64)
  match words, xs with
  | 2, x :: y :: r => do return (⟨← get x, ← get y, 0⟩, r)
  | 3, x :: y :: z :: r => do return (⟨← get x, ← get y, ← get z⟩, r)
  | _, _ => none

partial def readMasks (words n : Nat) (xs : List String) (acc : List Mask) : Option (List Mask) :=
  if n = 0 then (if xs.isEmpty then some acc else none)
  else match readMask words xs with
    | some (m, r) => readMasks words (n - 1) r (m :: acc)
    | none => none

def checkLine (line : String) : Bool :=
  let words := if line.startsWith "P" then 2 else 3
  match (line.splitOn " ").filter (· ≠ "") with
  | _ :: d :: rest =>
    match d.toNat?, readMask words rest with
    | some d, some (w, n :: rest) =>
      match n.toNat? with
      | some n => match readMasks words n rest [] with
        | some ms => ms.all (·.sub w) && d ≥ 3 &&
            prove 100000000 (ms.map fun m => ⟨w.a ^^^ m.a, w.b ^^^ m.b, w.c ^^^ m.c⟩) (d - 2)
        | none => false
      | none => false
    | _, _ => false
  | _ => false

def main (args : List String) : IO UInt32 := do
  let file :: rest := args | IO.eprintln "usage: ninetopo file [from] [to]"; return 2
  let lo := ((rest[0]?).bind (·.toNat?)).getD 0
  let hi := ((rest[1]?).bind (·.toNat?)).getD 1000000000
  let h ← IO.FS.Handle.mk file .read
  let mut k := 0
  let mut done := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    if line.startsWith "P" || line.startsWith "Q" then
      if lo ≤ k && k < hi then
        if checkLine line.trimAscii.toString then done := done + 1
        else
          IO.eprintln s!"rejected: certificate {k} of {file}"
          return 1
      k := k + 1
  IO.println s!"accepted {done} of {k}"
  return 0
