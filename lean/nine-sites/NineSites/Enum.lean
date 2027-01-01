import NineSites.TopoChecker

set_option autoImplicit false

/-!
# Enumerating the rays of a cone

Core Lean only. A ray is stored by its zero set among the rows inserted so far and by its values
on the rows still to come. `step` inserts one row. `NineSites.EnumSound` proves that every ray
of the final cone is in the list.
-/
namespace NineSites.Topo

/-- Add row `v`. -/
def Mask.set (m : Mask) (v : Nat) : Mask :=
  let w : UInt64 := (1 : UInt64) <<< (v % 64).toUInt64
  if v < 64 then ⟨m.a ||| w, m.b, m.c⟩ else if v < 128 then ⟨m.a, m.b ||| w, m.c⟩
  else ⟨m.a, m.b, m.c ||| w⟩

structure Ray where
  z : Mask
  y : List Int
deriving Inhabited

def combine (h k : Int) : List Int → List Int → List Int
  | x :: a, y :: b => (k * x + h * y) :: combine h k a b
  | _, _ => []

def gcdList : List Int → Nat → Nat
  | [], g => g
  | x :: a, g => if g = 1 then 1 else gcdList a (Nat.gcd g x.natAbs)

def scale (l : List Int) : List Int :=
  let g := gcdList l 0
  if g ≤ 1 then l else l.map (· / (g : Int))

/-- Rows after the first, for rays positive on the first row. -/
def positive : List Ray → List (Int × Ray)
  | [] => []
  | ⟨z, h :: t⟩ :: l => if 0 < h then (h, ⟨z, t⟩) :: positive l else positive l
  | ⟨_, []⟩ :: l => positive l

/-- The same for negative rays, with the absolute value. -/
def negative : List Ray → List (Int × Ray)
  | [] => []
  | ⟨z, h :: t⟩ :: l => if h < 0 then (-h, ⟨z, t⟩) :: negative l else negative l
  | ⟨_, []⟩ :: l => negative l

def level (r : Nat) : List Ray → List Ray
  | [] => []
  | ⟨z, h :: t⟩ :: l => if h = 0 then ⟨z.set r, t⟩ :: level r l else level r l
  | ⟨_, []⟩ :: l => level r l

/-- `z` shows that `a` and `b`, with common zeros `com`, are not adjacent. -/
@[inline] def third (com a b z : Mask) : Bool := com.sub z && !(z == com) && !(z == a) && !(z == b)

/-- Combine one positive ray with all negative ones. -/
def cross (d r : Nat) (zs : List Mask) (h : Int) (a : Ray) :
    List (Int × Ray) → List Ray → List Ray
  | [], acc => acc
  | (k, b) :: l, acc =>
    let com := a.z.inter b.z
    if com.count + 2 < d then cross d r zs h a l acc
    else if zs.any (third com a.z b.z) then cross d r zs h a l acc
    else cross d r zs h a l (⟨com.set r, scale (combine h k a.y b.y)⟩ :: acc)

def crossAll (d r : Nat) (zs : List Mask) (neg : List (Int × Ray)) :
    List (Int × Ray) → List Ray → List Ray
  | [], acc => acc
  | (h, a) :: l, acc => crossAll d r zs neg l (cross d r zs h a neg acc)

def step (d r : Nat) (l : List Ray) : List Ray :=
  let pos := positive l
  crossAll d r (l.map (·.z)) (negative l) pos (level r l ++ pos.map (·.2))

/-- Insert `n` rows, starting with row `r`. -/
def insertAll (d : Nat) : Nat → Nat → List Ray → List Ray
  | 0, _, l => l
  | n + 1, r, l => insertAll d n (r + 1) (step d r l)

end NineSites.Topo
