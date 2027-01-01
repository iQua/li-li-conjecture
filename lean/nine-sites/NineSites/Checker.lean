/-!
# An executable checker for signed cut certificates

This file uses only core Lean, so the checker can be compiled to a small native program.
`checkWith flow D c` is the decision procedure whose soundness is proved in
`NineSites.CheckerSound`, for every function `flow`. The program uses `findFlow`, which proposes a
transport by augmenting paths. It is a `partial` definition, opaque to the logic, and nothing is
proved about it: `runFlow` applies whatever it returns and re-examines every step.
-/
set_option autoImplicit false
namespace NineSites.Checker

/-- A table of distances, row by row, with 81 entries. -/
abbrev Table := Array Nat

@[inline] def Table.at (D : Table) (i j : Fin 9) : Nat := D.getD (9 * i.val + j.val) 0

@[inline] def all9 (p : Fin 9 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8

/-- Positive semimetric. -/
def isMetric (D : Table) : Bool :=
  all9 fun i => D.at i i == 0 && all9 fun j =>
    D.at i j == D.at j i && (i == j || decide (0 < D.at i j)) &&
      all9 fun k => decide (D.at i k ≤ D.at i j + D.at j k)

def isPrim (D : Table) (x y : Fin 9) : Bool :=
  x != y && all9 fun k => k == x || k == y || decide (D.at x y < D.at x k + D.at k y)

def isMax (D : Table) (x y : Fin 9) : Bool :=
  x != y && all9 fun k => k == x || k == y ||
    (decide (D.at x k < D.at x y + D.at y k) && decide (D.at y k < D.at x y + D.at x k))

/-- A signed family of sides, given by bit masks, and a common scale. -/
structure Cert where
  scale : Nat
  cuts : List (Nat × Int)

@[inline] def mem (S : Nat) (i : Fin 9) : Bool := S.testBit i.val

@[inline] def cuts2 (S : Nat) (x y : Fin 9) : Bool := mem S x != mem S y

/-- Total signed weight separating `s` and `t`. -/
def cover (cuts : List (Nat × Int)) (s t : Fin 9) : Int :=
  cuts.foldr (fun c acc => if cuts2 c.1 s t then c.2 + acc else acc) 0

/-- Sites requested from `x`. -/
def nbr (D : Table) (x : Fin 9) : Nat :=
  let b (y : Fin 9) : Nat := if isMax D x y then 1 <<< y.val else 0
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7 ||| b 8

/-- Sites requested from some site of `S`. -/
def opp (N : Fin 9 → Nat) (S : Nat) : Nat :=
  let b (y : Fin 9) : Nat := if mem S y then N y else 0
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7 ||| b 8

/-- A state: side, requested sites, sign. -/
structure Node where
  side : Nat
  opp : Nat
  plus : Bool
deriving Inhabited

@[inline] def Node.le (a b : Node) : Bool :=
  a.side &&& b.side == a.side && (!a.plus || b.plus || a.opp &&& b.side == a.opp)

@[inline] def orient (S : Nat) (x : Fin 9) : Nat := if mem S x then S else 511 ^^^ S

/-- The two signed states of every cut crossing the link `x → y`. -/
def states (N : Fin 9 → Nat) (cuts : List (Nat × Int)) (x y : Fin 9) : List (Node × Int) :=
  cuts.foldr (fun c acc =>
    if cuts2 c.1 x y then
      let S := orient c.1 x
      let o := opp N S
      (⟨S, o, true⟩, c.2) :: (⟨S, o, false⟩, -c.2) :: acc
    else acc) []

/-- Move mass upwards. Fails on any step that is not upwards or out of range. -/
def runFlow (node : Array Node) : List (Nat × Nat × Nat) → Array Int → Option (Array Int)
  | [], w => some w
  | (i, j, a) :: rest, w =>
    if i < node.size && j < node.size && (node.getD i default).le (node.getD j default) then
      let w := w.modify i (· - (a : Int))
      let w := w.modify j (· + (a : Int))
      runFlow node rest w
    else none

/-- The total of the positive entries. -/
def posSum (w : Array Int) : Int := w.toList.foldr (fun a acc => if 0 < a then a + acc else acc) 0

/-! ### Search for a transport (unverified) -/

structure Search where
  left : Array Nat
  right : Array Nat
  carry : Array (Array Nat)

/-- One breadth-first search from the supply `first`. Returns the end sink, the sink from which
each supply was reached, and the supply from which each sink was reached. -/
partial def bfs (adj : Array (Array Nat)) (s : Search) (first : Nat) :
    Option (Nat × Array Nat × Array Nat) := Id.run do
  let k := adj.size
  let none' := k
  let mut fromSink : Array Nat := Array.replicate k none'
  let mut fromSup : Array Nat := Array.replicate k none'
  let mut seen : Array Bool := (Array.replicate k false).set! first true
  let mut queue : Array Nat := #[first]
  let mut h := 0
  while h < queue.size do
    let r := queue[h]!
    h := h + 1
    for t in adj[r]! do
      if fromSup[t]! == none' then
        fromSup := fromSup.set! t r
        if s.right[t]! > 0 then return some (t, fromSink, fromSup)
        let row := s.carry[t]!
        for j in [0:k] do
          if row[j]! > 0 && !seen[j]! then
            seen := seen.set! j true
            fromSink := fromSink.set! j t
            queue := queue.push j
  return none

partial def saturate (adj : Array (Array Nat)) (s : Search) (first : Nat) : Search :=
  if s.left[first]! == 0 then s else
  match bfs adj s first with
  | none => s
  | some (t, fromSink, fromSup) => Id.run do
    let mut z := min s.left[first]! s.right[t]!
    let mut sink := t
    let mut sup := fromSup[t]!
    while sup != first do
      sink := fromSink[sup]!
      z := min z (s.carry[sink]!)[sup]!
      sup := fromSup[sink]!
    let mut carry := s.carry
    sink := t
    sup := fromSup[t]!
    carry := carry.modify sink (fun r => r.modify sup (· + z))
    while sup != first do
      sink := fromSink[sup]!
      let p := fromSup[sink]!
      let old := sup
      carry := carry.modify sink (fun r => (r.modify old (· - z)).modify p (· + z))
      sup := p
    return saturate adj ⟨s.left.modify first (· - z), s.right.modify t (· - z), carry⟩ first

def findFlow (node : Array Node) (w : Array Int) : List (Nat × Nat × Nat) := Id.run do
  let mut sup : Array Nat := #[]
  let mut sink : Array Nat := #[]
  for i in [0:w.size] do
    if w[i]! > 0 then sup := sup.push i
    else if w[i]! < 0 then sink := sink.push i
  let k := max sup.size sink.size
  let adj := (Array.range k).map fun a =>
    if a < sup.size then
      (Array.range sink.size).filter fun b => (node[sup[a]!]!).le node[sink[b]!]!
    else #[]
  let mut s : Search :=
    ⟨(Array.range k).map fun a => if a < sup.size then w[sup[a]!]!.toNat else 0,
     (Array.range k).map fun b => if b < sink.size then (-w[sink[b]!]!).toNat else 0,
     Array.replicate k (Array.replicate k 0)⟩
  for c in [0:k + 1] do
    for a in [0:sup.size] do
      if adj[a]!.size == c then s := saturate adj s a
  let mut out := []
  for b in [0:sink.size] do
    for a in [0:sup.size] do
      let z := (s.carry[b]!)[a]!
      if z > 0 then out := (sup[a]!, sink[b]!, z) :: out
  return out

/-! ### The checker -/

/-- A proposed transport for given states and masses. -/
abbrev Flow := Array Node → Array Int → List (Nat × Nat × Nat)

/-- The upper-set test on one directed link, certified by the transport that `flow` proposes. -/
def payOne (flow : Flow) (N : Fin 9 → Nat) (cuts : List (Nat × Int)) (budget : Nat) (x y : Fin 9) : Bool :=
  let st := states N cuts x y
  let node := (st.map (·.1)).toArray
  let w := (st.map (·.2)).toArray
  match runFlow node (flow node w) w with
  | none => false
  | some w' => decide (posSum w' ≤ (budget : Int))

/-- The complete test of one certificate, with any proposed transports. -/
def checkWith (flow : Flow) (D : Table) (c : Cert) : Bool :=
  let tab := #[nbr D 0, nbr D 1, nbr D 2, nbr D 3, nbr D 4, nbr D 5, nbr D 6, nbr D 7, nbr D 8]
  let N : Fin 9 → Nat := fun x => tab.getD x.val 0
  isMetric D && decide (0 < c.scale) &&
  (all9 fun x => all9 fun y =>
    (!isMax D x y || decide ((c.scale * D.at x y : Nat) ≤ cover c.cuts x y))) &&
  (all9 fun x => all9 fun y =>
    (!isPrim D x y || !decide (x.val < y.val) || payOne flow N c.cuts (c.scale * D.at x y) x y))

/-- The test run by the native program. -/
def check (D : Table) (c : Cert) : Bool := checkWith findFlow D c

/-- Expand the 36 upper triangular entries. -/
def expand (key : Array Nat) : Table :=
  (Array.range 81).map fun p =>
    let i := p / 9
    let j := p % 9
    if i == j then 0 else
      let a := min i j
      let b := max i j
      key.getD (a * 9 + b - (a + 1) * (a + 2) / 2) 0

end NineSites.Checker
