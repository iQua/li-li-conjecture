import NineSites.Insertion

set_option autoImplicit false

/-!
# Suggestions: dual bases and first rays

Core Lean only. Nothing in this file is used in a proof. All results are checked by the callers.
-/
namespace NineSites.Topo

structure Frame where
  b : Array Int
  y : Array (Array Int)
  det : Int
deriving Inhabited

def unit (i : Nat) : Array Int := (Array.replicate 37 (0 : Int)).setIfInBounds i 1

/-- Directions with constant diagonal zero. -/
def Frame.init : Frame :=
  ⟨Array.replicate 36 (-1), (Array.range 36).map fun i => unit (i + 1), 1⟩

def Frame.pivot (f : Frame) (rows : Array Row) (i k : Nat) : Frame :=
  let r := rows.getD i default
  let yk := f.y.getD k #[]
  let p := ev yk r
  let z : Int := p.natAbs
  let yk := if p < 0 then yk.map (- ·) else yk
  let det := f.det
  let y := f.y.mapIdx fun j v =>
    if j = k then yk else
    let a := ev v r
    if a = 0 && z == det then v else Array.zipWith (fun s t => (z * s - a * t) / det) v yk
  ⟨f.b.setIfInBounds k i, y, z⟩

def bitsTo (m : Mask) : Nat → List Nat → List Nat
  | 0, l => l
  | i + 1, l => bitsTo m i (if m.has i then i :: l else l)

/-- The elements of a mask below `n`. -/
def bits (n : Nat) (m : Mask) : List Nat := bitsTo m n []

/-- The unused vector on which `r` has the least nonzero value. -/
def leastValue (y : Array (Array Int)) (used : Mask) (r : Row) : Nat → Nat → Nat → Nat × Nat
  | 0, best, id => (best, id)
  | j + 1, best, id =>
    if best = 1 then (best, id)
    else if used.has j then leastValue y used r j best id
    else
      let a := (ev (y.getD j #[]) r).natAbs
      if a != 0 && (best = 0 || a < best) then leastValue y used r j a j
      else leastValue y used r j best id

def fitLoop (rows : Array Row) (rank : Nat) (added : Mask) :
    List Nat → Frame → Mask → Nat → Frame
  | [], f, _, _ => f
  | i :: l, f, used, k =>
    if k = rank then f
    else if added.has i then fitLoop rows rank added l f used k
    else
      let (best, id) := leastValue f.y used (rows.getD i default) 36 0 0
      if best = 0 then fitLoop rows rank added l f used k
      else fitLoop rows rank added l (f.pivot rows i id) (used.set id) (k + 1)

/-- Which basis vectors belong to rows in `w`? -/
def usedLoop (b : Array Int) (w : Mask) : Nat → Mask → Mask → Nat → Mask × Mask × Nat
  | 0, added, used, k => (added, used, k)
  | j + 1, added, used, k =>
    let i := b.getD j (-1)
    if 0 ≤ i && w.has i.toNat then usedLoop b w j (added.set i.toNat) (used.set j) (k + 1)
    else usedLoop b w j added used k

/-- Make a basis of `rank` rows out of the rows in `w`. -/
def Frame.fit (f : Frame) (rows : Array Row) (w : Mask) (rank : Nat) : Frame :=
  let (added, used, k) := usedLoop f.b w 36 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ 0
  if k = rank then f else fitLoop rows rank added (bits rows.size w) f used k

/-- The basis rows inside `w` and their dual vectors. -/
def Frame.basis (f : Frame) (w : Mask) : List (Nat × Array Int) := Id.run do
  let mut l := []
  for j in [0:36] do
    let b := f.b.getD j (-1)
    if 0 ≤ b && w.has b.toNat then l := (b.toNat, f.y.getD j #[]) :: l
  return l

def mix (x : UInt64) : UInt64 :=
  let x := x + 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

/-- Walk from the interior direction to a ray. -/
def Frame.seed (f : Frame) (rows : Array Row) (w : Mask) (rank : Nat) (rnd : UInt64) :
    Frame × Array Int := Id.run do
  let mut f := f.fit rows w rank
  let mut rnd := rnd
  let ws := bits rows.size w
  let anchor := ws.headD 0
  let mut zero : Mask := ⟨0, 0, 0⟩
  let mut val := Array.replicate rows.size (1 : Int)
  if !f.b.contains (anchor : Int) then
    for k in [0:36] do
      if ev (f.y.getD k #[]) (rows.getD anchor default) != 0 then
        f := f.pivot rows anchor k
        break
  for _ in [0:200] do
    let u0 := zero.set anchor
    let mut gained := 0
    for j in [0:36] do
      let b := f.b.getD j (-1)
      if 0 ≤ b && u0.has b.toNat then gained := gained + 1
    for v in ws do
      if gained < rank && u0.has v && !f.b.contains (v : Int) then
        for j in [0:36] do
          let b := f.b.getD j (-1)
          if (b < 0 || !u0.has b.toNat) &&
              ev (f.y.getD j #[]) (rows.getD v default) != 0 then
            f := f.pivot rows v j
            gained := gained + 1
            break
    let mut pick := 99
    let mut target := 99
    let mut mx : UInt64 := 0
    for j in [0:36] do
      let b := f.b.getD j (-1)
      if 0 ≤ b && w.has b.toNat then
        if !u0.has b.toNat then
          rnd := mix rnd
          if pick = 99 || mx < rnd then
            pick := j
            mx := rnd
        if b == (anchor : Int) then target := j
    if pick = 99 then
      let h := f.y.getD target #[]
      let g : Int := gcdFrom h h.size 0
      return (f, h.map (· / g))
    let dir := f.y.getD pick #[]
    let mut a : Int := 0
    let mut c : Int := 1
    for j in ws do
      if !zero.has j then
        let x := ev dir (rows.getD j default)
        let v := val.getD j 0
        if a * v < x * c then
          c := v
          a := x
    let mut g : Nat := 0
    for j in ws do
      if !zero.has j then
        let v := val.getD j 0 * a - c * ev dir (rows.getD j default)
        val := val.setIfInBounds j v
        g := euclid v.natAbs g
    for j in ws do
      if !zero.has j then
        let v := val.getD j 0 / (g : Int)
        val := val.setIfInBounds j v
        if v = 0 then zero := zero.set j
  return (f, #[])

end NineSites.Topo
