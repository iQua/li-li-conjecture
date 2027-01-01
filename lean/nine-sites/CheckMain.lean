import NineSites.Checker

/-!
Native driver: `ninecheck prices.bin payments.bin rest.bin start end`.
It reads the 36-byte prices and the signed payment stream, runs the checker whose soundness is
proved in `NineSites.CheckerSound`, and writes the prices without a signed payment to `rest.bin`.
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

def main (args : List String) : IO UInt32 := do
  let [prices, pays, rest, a, b] := args | throw (IO.userError "usage")
  let some a := a.toNat? | throw (IO.userError "start")
  let some b := b.toNat? | throw (IO.userError "end")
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
  let mut terms := 0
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
      if check D c then
        good := good + 1
        terms := terms + c.cuts.length
      else throw (IO.userError s!"rejected price {i}")
  if rd.pos != rd.data.size then throw (IO.userError "trailing payments")
  IO.println s!"Range {a} {b} accepted {good} left {left} weights {terms}"
  return 0
