import NineSites.Census

set_option autoImplicit false

/-!
# One finite decision for the nine-site census

Ranges are half-open. The final range is truncated by Array.extract.
Every task computes the two exact subtotals. Failure of any task makes the
whole sum fail.
-/

namespace NineSites.Replay.Count
open Topo

abbrev Data := Array (Array Int)
abbrev Total := Option (Nat × Nat)

def interval (d : Data) (k : Nat) : Total :=
  let a := 1000 * k
  let b := d.extract a (a + 1000)
  part b 0 b.size

def plus (x y : Total) : Total :=
  match x, y with
  | some (u, v), some (a, b) => some (u + a, v + b)
  | _, _ => none

@[noinline] def parallel (d : Data) (l : List Nat) : List Total :=
  let jobs := l.map fun i => Task.spawn fun _ => interval d i
  jobs.map fun t => t.get

def check (d : Data) : Bool :=
  decide (d.size = 1056368) && distinct d &&
  decide ((parallel d (List.range 1057)).foldl plus (some (0,0)) =
    some (91726276684800, 2550642533560))

end NineSites.Replay.Count
