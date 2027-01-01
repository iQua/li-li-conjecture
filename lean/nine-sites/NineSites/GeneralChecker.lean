import NineSites.Checker
import Std.Data.HashMap

/-!
# An executable checker for the general certificates

Sets of ordered pairs of sites are masks with bit `9 * i + j` for the pair `(i, j)`. A row is one
of the five inequalities of `Row`, already written with explicit sets. The checker expands all
rows and the proposed price inequality into coordinates, and adds the coefficients of coordinates
related by an isometry of the price. No total may be positive. The table of coordinates and the
isometries used for the matching are computed by `plan`, about which nothing is proved.
-/
set_option autoImplicit false
namespace NineSites.Checker

@[inline] def pm (S : Nat) (i j : Fin 9) : Bool := S.testBit (9 * i.val + j.val)

/-- Union of nine masks. -/
@[inline] def or9 (b : Fin 9 → Nat) : Nat :=
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7 ||| b 8

/-- The mask of the pairs satisfying `p`. -/
@[inline] def pairMask (p : Fin 9 → Fin 9 → Bool) : Nat :=
  or9 fun i => (or9 fun j => if p i j then 1 <<< j.val else 0) <<< (9 * i.val)

/-- Pairs whose first member is in `W`. -/
def rows (W : Nat) : Nat :=
  or9 fun i => if mem W i then 511 <<< (9 * i.val) else 0

/-- Pairs inside `W`. -/
def sq (W : Nat) : Nat :=
  let w := W &&& 511
  or9 fun i => if mem W i then w <<< (9 * i.val) else 0

inductive Key where
  /-- shared budget of a link -/
  | pay (x y : Fin 9)
  /-- rate of the messages from `x` to `y` -/
  | rate (x y : Fin 9)
  /-- prefix innovation -/
  | q (x y : Fin 9) (W U : Nat)
  /-- residual entropy -/
  | g (F U : Nat)
deriving DecidableEq, Hashable, Inhabited

abbrev Term := Key × Int

inductive Row where
  /-- prefix order -/
  | qord (k : Nat) (x y : Fin 9) (W U W' U' : Nat)
  /-- prefix identity, with either sign -/
  | qsum (k : Int) (W U : Nat) (comps : List Nat)
  /-- link budget -/
  | budget (k : Nat) (x y : Fin 9) (W U W' U' : Nat)
  /-- supermodularity of the residual -/
  | sub (k : Nat) (F U F' U' : Nat) (c1 c2 c3 c4 : List Nat)
  /-- monotonicity of the residual -/
  | mon (k : Nat) (F U F' U' : Nat) (c1 c2 : List Nat)

def fin9 : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- `a` times the total rate of the messages in `U`. -/
def rateTerms (a : Int) (U : Nat) : List Term :=
  fin9.flatMap fun x => fin9.filterMap fun y => if pm U x y then some (.rate x y, a) else none

/-- Split the residual along the given components. A part without hidden messages is zero. Hidden
messages between different parts are recovered from the known links and do not contribute. -/
def splitTerms (a : Int) : List Nat → Nat → Nat → Option (List Term)
  | [], _, U => if (all9 fun i => all9 fun j => !pm U i j) then some [] else none
  | T :: cs, F, U =>
    let s := sq T
    let s' := sq (511 ^^^ T)
    if F == (F &&& s) ||| (F &&& s') then
      if U &&& s == 0 then splitTerms a cs (F &&& s') (U &&& s')
      else (splitTerms a cs (F &&& s') (U &&& s')).map ((.g (F &&& s) (U &&& s), a) :: ·)
    else none

/-- `a` times the residual of `(F, U)`. `L` is the set of all links. -/
def residualTerms (L : Nat) (a : Int) (F U : Nat) (cs : List Nat) : Option (List Term) :=
  if F == L then some (rateTerms a U) else splitTerms a cs F U

@[inline] def app3 (a b : Option (List Term)) : Option (List Term) :=
  match a, b with
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- A row as a linear form that is nonnegative on every protocol. -/
def rowTerms (L : Nat) : Row → Option (List Term)
  | .qord k x y W U W' U' =>
    if W &&& W' == W && U &&& U' == U && U &&& rows W == U then
      some [(.q x y W' U', (k : Int)), (.q x y W U, -(k : Int))]
    else none
  | .qsum a W U cs =>
    if U &&& rows W == U then
      let qs := fin9.flatMap fun x => fin9.filterMap fun y =>
        if mem W x && !mem W y && pm L x y then some (.q x y W U, a) else none
      app3 (some (qs ++ rateTerms (-a) U)) (residualTerms L a (L &&& sq W) U cs)
    else none
  | .budget k x y W U W' U' =>
    some [(.pay x y, (k : Int)), (.q x y W U, -(k : Int)), (.q y x W' U', -(k : Int))]
  | .sub k F U F' U' c1 c2 c3 c4 =>
    app3 (app3 (residualTerms L k (F ||| F') (U ||| U') c1) (residualTerms L k (F &&& F') (U &&& U') c2))
      (app3 (residualTerms L (-(k : Int)) F U c3) (residualTerms L (-(k : Int)) F' U' c4))
  | .mon k F U F' U' c1 c2 =>
    if F &&& F' == F && U &&& U' == U then
      app3 (residualTerms L k F' U' c1) (residualTerms L (-(k : Int)) F U c2)
    else none

def allTerms (L : Nat) : List Row → Option (List Term)
  | [] => some []
  | r :: rs => app3 (rowTerms L r) (allTerms L rs)

/-- Minus `scale` times the price inequality. -/
def slackTerms (D : Table) (L M : Nat) (scale : Nat) : List Term :=
  (fin9.flatMap fun x => fin9.filterMap fun y =>
    if x.val < y.val && pm L x y then some (.pay x y, -((scale * D.at x y : Nat) : Int)) else none) ++
  (fin9.flatMap fun x => fin9.filterMap fun y =>
    if pm M x y then some (.rate x y, ((scale * D.at x y : Nat) : Int)) else none)

/-! ### Isometries -/

abbrev Perm := Array (Fin 9)

@[inline] def Perm.fn (p : Perm) (i : Fin 9) : Fin 9 := p.getD i.val 0

def isIso (D : Table) (p : Perm) : Bool :=
  all9 fun i => all9 fun j => D.at (p.fn i) (p.fn j) == D.at i j

def mapSet (f : Fin 9 → Fin 9) (W : Nat) : Nat := or9 fun i => if mem W i then 1 <<< (f i).val else 0

def mapPairs (f : Fin 9 → Fin 9) (S : Nat) : Nat :=
  or9 fun i => (mapSet f (S >>> (9 * i.val))) <<< (9 * (f i).val)

@[inline] def mkPay (x y : Fin 9) : Key := if x.val < y.val then .pay x y else .pay y x

def relabel (f : Fin 9 → Fin 9) : Key → Key
  | .pay x y => mkPay (f x) (f y)
  | .rate x y => .rate (f x) (f y)
  | .q x y W U => .q (f x) (f y) (mapSet f W) (mapPairs f U)
  | .g F U => .g (mapPairs f F) (mapPairs f U)

/-- Add all terms into the table `slots`. Each term is matched directly or by an isometry. -/
def addTerms (slots : Array Key) (perms : Array Perm) :
    List Term → List (Nat × Nat) → Array Int → Option (Array Int)
  | [], _, tot => some tot
  | _ :: _, [], _ => none
  | (k, c) :: ts, (i, p) :: ws, tot =>
    if i < slots.size && (k == slots.getD i default ||
        p < perms.size && relabel (perms.getD p #[]).fn k == slots.getD i default) then
      addTerms slots perms ts ws (tot.modify i (· + c))
    else none

/-- The untrusted matching. -/
structure Plan where
  slots : Array Key
  place : List (Nat × Nat)

def inversePerm (p : Perm) : Perm :=
  fin9.foldl (fun (q : Perm) i => q.setIfInBounds (p.fn i).val i) (Array.replicate 9 0)

/-- Give every term the slot of its orbit. `perms` should be closed under inverses. -/
def plan (perms : Array Perm) (ts : List Term) : Plan := Id.run do
  let index : Std.HashMap Perm Nat :=
    Std.HashMap.ofList ((List.range perms.size).map fun i => (perms[i]!, i))
  let mut table : Std.HashMap Key (Nat × Nat) := {}
  let mut slots : Array Key := #[]
  let mut place : Array (Nat × Nat) := #[]
  for (k, _) in ts do
    match table[k]? with
    | some w => place := place.push w
    | none =>
      let s := slots.size
      slots := slots.push k
      -- the image of `k` under `p` returns to `k` by the inverse of `p`
      for p in perms do
        table := table.insertIfNew (relabel p.fn k) (s, (index[inversePerm p]?).getD 0)
      table := table.insert k (s, 0)
      place := place.push (s, 0)
  return ⟨slots, place.toList⟩

structure GenCert where
  scale : Nat
  perms : Array Perm
  rows : List Row

/-- The complete test of one general certificate. -/
def checkGeneral (D : Table) (c : GenCert) : Bool :=
  let L := pairMask (isPrim D)
  let M := pairMask (isMax D)
  isMetric D && decide (0 < c.scale) && c.perms.all (isIso D) &&
  match allTerms L c.rows with
  | none => false
  | some ts =>
    let all := slackTerms D L M c.scale ++ ts
    let pl := plan c.perms all
    match addTerms pl.slots c.perms all pl.place (Array.replicate pl.slots.size 0) with
    | none => false
    | some tot => tot.all fun z => decide (z ≤ 0)

end NineSites.Checker
