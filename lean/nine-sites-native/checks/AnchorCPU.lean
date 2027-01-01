import KeySearch
namespace NineSites.Replay.Anchor
open Topo Checker
def numbers : List Nat := [0, 2, 241, 242, 249, 313, 5654, 5663, 5682]

def representative (i : Nat) : Array Int :=
  if i == 0 then #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] else
  if i == 2 then #[3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1] else
  if i == 241 then #[2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, -1, -1, 0, 0] else
  if i == 242 then #[2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, -1, 0, 0, 0, 1, 1, -1, -1, 0, 0] else
  if i == 249 then #[2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 1, 1, -1, 1, 0, 0, 0, 1, -1, 1, -1, 0, 0] else
  if i == 313 then #[5, 5, 3, 3, 3, 3, 1, 1, 1, 3, 3, 1, 1, 3, -1, 1, 1, 1, -1, 3, 1, 1, 1, 1, -1, -1, 1, 1, -3, -1, -1, 1, 1, -1, 3, -1, 3] else
  if i == 5654 then #[5, 3, 3, 1, 3, 1, 1, 1, 3, 3, -1, 1, 3, -1, 3, 1, 1, -1, 3, -1, 1, 1, 1, -1, -1, 3, 1, 1, -3, -1, 1, 1, 1, 3, -1, 3, -1] else
  if i == 5663 then #[5, 3, 3, 1, 3, 1, 1, 1, 3, 3, -1, 1, 3, -1, 3, 1, 1, -1, 3, -1, 1, 1, 1, -1, -1, -1, 1, 1, -3, -1, 1, 1, 1, -1, 3, -1, 3] else
  if i == 5682 then #[5, 3, 3, 1, 3, 1, 1, 1, 3, 3, -1, 1, 3, -1, -1, 1, 1, -1, -1, 3, 1, 1, 1, -1, -1, -1, 1, 1, -3, -1, 1, 1, 1, -1, 3, -1, 3] else
  #[]

def lengths : Array Nat := #[1, 2, 3, 3, 3, 3, 2, 4, 3, 2, 4, 2, 4, 3, 3, 3, 1, 3, 5, 4, 4, 2, 4, 2, 5, 3, 4, 4, 3, 5, 2, 3, 1, 5, 3, 2]

/-- Scale seven. Convert to the signed coordinates and pair order used by the checker. -/
def point : Array Int :=
  pairArray.foldl (fun xs ij =>
    let (i, j) := ij
    let q := i * (17 - i) / 2 + (j - i - 1)
    xs.push (7 - 2 * (lengths.getD q 0 : Int))) #[7]

def d0 : Table := expand #[1, 3, 2, 4, 3, 3, 2, 3, 2, 3, 3, 4, 2, 3, 4, 3, 1, 4, 4, 3, 2, 4, 1, 3, 4, 5, 5, 3, 2, 3, 2, 3, 4, 5, 2, 5]
def d1 : Table := expand #[4, 1, 3, 2, 4, 4, 2, 4, 3, 1, 2, 4, 4, 4, 2, 2, 3, 3, 5, 3, 3, 3, 5, 3, 3, 3, 2, 2, 4, 4, 2, 2, 4, 4, 2, 6]

def bind (d : Data) (b : ByteArray) : Bool :=
  d.size == 1056368 && d.getD 1056367 #[] == point &&
  (numbers.all fun j => decide (j < d.size) && d.getD j #[] == representative j) &&
  price b 7254923 == d0 && price b 7254924 == d1

end NineSites.Replay.Anchor
