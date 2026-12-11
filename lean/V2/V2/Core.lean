import Lean

namespace V2
structure Edge where
  u : Nat
  v : Nat
  w : Nat
  deriving Inhabited, Repr
structure Demand where
  src : Nat
  dst : Nat
  decoder : Array Nat
  lower : Nat
  deriving Inhabited, Repr
structure Step where
  src : Nat
  dst : Nat
  sent : Nat
  arrived : Nat
  native : Option Nat
  deps : Array Nat
  edge : Option Nat
  deriving Inhabited, Repr
structure Case where
  n : Nat
  edges : Array Edge
  demands : Array Demand
  steps : Array Step
  tree : Array (Nat × Nat)
  pot : Array (Array Nat)
  rounds : Nat
  deriving Inhabited, Repr

private def xor (x y : Nat) : Nat := Nat.xor x y
private def sameEdge (e : Edge) (u v : Nat) : Bool :=
  (e.u == u && e.v == v) || (e.u == v && e.v == u)
private def edgeKey (n : Nat) (e : Edge) : Nat := min e.u e.v * n + max e.u e.v

def graphOK (c : Case) : Bool := Id.run do
  if c.n == 0 then return false
  let mut seen := Array.replicate (c.n*c.n) false
  for e in c.edges do
    if !(e.u < c.n && e.v < c.n && e.u != e.v) then return false
    let k := edgeKey c.n e
    if seen[k]! then return false
    seen := seen.set! k true
  for d in c.demands do
    if !(d.src < c.n && d.dst < c.n && d.src != d.dst) then return false
  if c.tree.size + 1 != c.n then return false
  let mut reached := (Array.replicate c.n false).set! 0 true
  for (v,i) in c.tree do
    if !(v < c.n && i < c.edges.size) then return false
    let e := c.edges[i]!
    if reached[v]! || !((e.u == v && reached[e.v]!) || (e.v == v && reached[e.u]!)) then return false
    reached := reached.set! v true
  return reached.all id

def replayOK (c : Case) : Bool := Id.run do
  let mut used := Array.replicate c.edges.size false
  let mut words : Array Nat := #[]
  for p in c.steps do
    if !(p.src < c.n && p.dst < c.n && p.arrived <= c.rounds) then return false
    let mut z := 0
    if let some j := p.native then
      if !(j < c.demands.size && c.demands[j]!.src == p.src) then return false
      z := 2^j
    for j in p.deps do
      if !(j < words.size && c.steps[j]!.dst == p.src && c.steps[j]!.arrived <= p.sent) then return false
      z := xor z words[j]!
    match p.edge with
    | none =>
      if !(p.src == p.dst && p.sent == p.arrived) then return false
    | some k =>
      if !(k < c.edges.size && sameEdge c.edges[k]! p.src p.dst && p.arrived == p.sent+1) then return false
      if used[k]! then return false
      used := used.set! k true
    words := words.push z
  for i in [:c.demands.size] do
    let d := c.demands[i]!
    let mut z := 0
    for j in d.decoder do
      if !(j < words.size && c.steps[j]!.dst == d.dst) then return false
      z := xor z words[j]!
    if z != 2^i then return false
  return used.all id

def potentialOK (c : Case) (i : Nat) : Bool := Id.run do
  if !(i < c.demands.size && i < c.pot.size) then return false
  let p := c.pot[i]!
  let d := c.demands[i]!
  if !(p.size == c.n && d.src < c.n && d.dst < c.n && p[d.src]! == 0 && d.lower <= p[d.dst]!) then return false
  return c.edges.all fun e => e.u < c.n && e.v < c.n && p[e.u]! <= p[e.v]!+e.w && p[e.v]! <= p[e.u]!+e.w

def metricOK (c : Case) (q h : Nat) : Bool :=
  c.pot.size == c.demands.size && (List.range c.demands.size).all (potentialOK c) &&
  c.edges.foldl (fun b e => b+e.w) 0 == q && c.demands.foldl (fun b e => b+e.lower) 0 == h

def subcubicLeavesOK (c : Case) : Bool := Id.run do
  let mut deg := Array.replicate c.n 0
  for e in c.edges do
    if !(e.u < c.n && e.v < c.n) then return false
    deg := deg.set! e.u (deg[e.u]!+1)
    deg := deg.set! e.v (deg[e.v]!+1)
  if !(deg.all (· <= 3) && deg.any (· == 3)) then return false
  let mut seen := Array.replicate c.n false
  for d in c.demands do
    for v in [d.src,d.dst] do
      if !(v < c.n && deg[v]! == 1 && !seen[v]!) then return false
      seen := seen.set! v true
  return true

structure Route where
  name : Nat
  amount : Nat
  path : Array Nat
  deriving Inhabited, Repr

def primalOK (c : Case) (routes : Array Route) (scale each : Nat) : Bool := Id.run do
  if !(0 < scale && 0 < each) then return false
  let mut loads := Array.replicate c.edges.size 0
  let mut yields := Array.replicate c.demands.size 0
  for row in routes do
    if !(row.name < c.demands.size && 0 < row.amount) then return false
    let d := c.demands[row.name]!
    let mut v := d.src
    for i in row.path do
      if !(i < c.edges.size) then return false
      let e := c.edges[i]!
      if v == e.u then v := e.v
      else if v == e.v then v := e.u
      else return false
      loads := loads.set! i (loads[i]!+row.amount)
    if v != d.dst then return false
    yields := yields.set! row.name (yields[row.name]!+row.amount)
  return loads.all (· <= scale) && yields.all (· == each)

/- Common edge-potential argument on genuine undirected walks: reversing an
edge does not introduce a different capacity entry. -/
inductive Walk : Nat → Nat → Nat → Type where
  | nil (v : Nat) : Walk v v 0
  | cons {u v t w n : Nat} : Walk v t n → Walk u t (w+n)

def Walk.PotentialValid (pi : Nat → Nat) {s t l : Nat} : Walk s t l → Prop
  | .nil _ => True
  | .cons (u := u) (v := v) (w := w) q => pi v <= pi u+w ∧ q.PotentialValid pi

theorem potential_lower (pi : Nat → Nat) {s t l : Nat} (p : Walk s t l)
    (hp : p.PotentialValid pi) : pi t <= pi s+l := by
  induction p with
  | nil => simp
  | cons q ih =>
    simp only [Walk.PotentialValid] at hp
    have hh := ih hp.2
    omega

end V2
