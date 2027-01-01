import PriceCPU
import NineSites.Loss.ChargeChecker

set_option autoImplicit false

/-!
A signed or general proof must pass the exact charge test on the table
read at the given index. This includes every restriction admitted by
Checker.within. The inputs are those of the decisions on the certificates.
-/
namespace NineSites.Replay.Sharp
open Checker

def valid (d : Table) : Option Pay.Offer → Bool
  | none => false
  | some (.inl c) => checkSharp d c
  | some (.inr c) => checkGeneralSharp d c

def region (b : ByteArray) (lo hi : Nat) (raw : ByteArray) (general signed : String) : Bool :=
  let m := Pay.collect general signed
  allPar (sections lo hi 1700) (fun r => inBlock r fun i =>
    let d := price b i
    valid d (Pay.propose m raw lo hi i d))

end NineSites.Replay.Sharp
