import ParallelVisit
import MaskFilter
import NineSites.Match

/-!
Batches from one pending stack. Each task works on one tangent cone.
Inserting the returned records and checking the stop condition stay serial.
-/
namespace NineSites.Topo.Front
open ParallelMasks MaskFilter
set_option autoImplicit false

abbrev Entry := Item × Nat

inductive JobResult where
  | failed
  | deferred (q : Entry)
  | finished (z : Mask) (size : Nat) (items : List Pending)

def candidate (table : List Hint) (x : Array Int) (v : Int) (p : Nat) (r : Row)
    (xs : List (Int × Nat × Row)) (it : Item) : Pending :=
  let (z,t) := it
  let (a,c,m) := ratio t xs (ev t r) v ((⟨0,0,0⟩ : Mask).set p)
  let w := z.join m
  ⟨w, fun _ => join (-a) c t x, fast table w⟩

theorem candidate_eq (e : Env) :
    candidate (e.G.map attach) = plan e := by
  funext x v p r xs it
  rcases it with ⟨z,t⟩
  simp only [candidate, plan, fast_eq]

@[noinline] def worker (e : Env) (rec : Solver) (table : List Hint) (k : Nat)
    (f : Frame) (q : Entry) : JobResult :=
  let ((z,x),size) := q
  let sol := solve e.rows z (e.d - 1) (if k < 128 then 320000 else 6500000) f
  if sol.1.isNone && k < 128 then .deferred q else
  match (e.deep rec z sol).1 with
  | none => .failed
  | some l =>
    match e.ws.filterMap fun p =>
      let v := ev x p.2; if 0 < v then some (v,p) else none with
    | [] => .failed
    | (v,p,r) :: xs => .finished z size (l.map (candidate table x v p r xs))

def consume (e : Env) (k : Nat) (s : St) : JobResult → Option St
  | .failed => none
  | .deferred q =>
    some { s with stacks := s.stacks.modify (k+128) (q :: ·) }
  | .finished z size items =>
    let ⟨known,reps,done,stacks,pending,aim,cover⟩ := s
    let ⟨known,reps,done,stacks,pending,aim,cover⟩ :=
      items.foldl (insertPlan e) ⟨known,reps,done,stacks,pending - size,aim,
        bump false e.rows.size (e.closure z) cover⟩
    some ⟨known,reps,done.insert z,stacks,pending,aim,cover⟩

def applyAll (e : Env) (k : Nat) : List JobResult → St → Option St
  | [], s => some s
  | a :: xs, s =>
    match consume e k s a with
    | none => none
    | some u => applyAll e k xs u

def parallel (e : Env) (rec : Solver) (table : List Hint) (k : Nat) (f : Frame)
    (todo : List Entry) : List JobResult :=
  parallelMap (worker e rec table k f) (divide 0 todo.length todo)

theorem parallel_eq (e : Env) (rec : Solver) (table : List Hint) (k : Nat)
    (f : Frame) (todo : List Entry) :
    parallel e rec table k f todo = todo.map (worker e rec table k f) := by
  rw [parallel, parallelMap_eq, divide_flat]

structure Params where
  width : Nat
  batches : Nat
  log : Bool
  shortSeed : Bool

def record (cfg : Params) (fuel k : Nat) (s : St) (todo : List Entry) : List Entry :=
  if cfg.log then dbgTrace
    s!"B {cfg.batches-fuel} stack {k} jobs {todo.length} known {s.known.size} done {s.done.size} pending {s.pending}"
    (fun _ => todo) else todo

theorem record_eq (cfg : Params) (fuel k : Nat) (s : St) (todo : List Entry) :
    record cfg fuel k s todo = todo := by simp [record, dbgTrace]

def walk (cfg : Params) (e : Env) (rec : Solver) (table : List Hint)
    (f : Frame) : Nat → St → Option (List Item)
  | 0, _ => none
  | fuel+1, s =>
    match firstStack s.stacks 256 0 with
    | none => if e.stops s 1 then some s.reps else none
    | some k =>
      if e.stopNow s k then some s.reps else
      let tasks := s.stacks.getD k []
      let count := max cfg.width 1
      let todo := tasks.take count
      let aim := if (s.ready e k).isSome then s.pending * 85 / 100 else s.aim
      let s := {s with stacks := s.stacks.setIfInBounds k (tasks.drop count), aim := aim}
      let todo := record cfg fuel k s todo
      match applyAll e k (parallel e rec table k f todo) s with
      | none => none
      | some u => walk cfg e rec table f fuel u

def shortSeed (rows : Array Row) (ws : List (Nat × Row)) (w : Mask) (d : Nat)
     (f : Frame) : Frame × Array Int := Id.run do
  let mut f := f
  let mut value := 999
  let mut best := #[]
  for i in [1:200] do
    let (g, x) := f.seed rows w d i.toUInt64
    f := g
    if let some z := zeroSet x ws ⟨0, 0, 0⟩ then
      if x.size == 37 && z.count < value && z.count >= 35 then
        value := z.count
        best := x
        if value <= 40 then break
  return (f,best)


def firstRay (cfg : Params) (rows : Array Row) (ws : List (Nat × Row)) (w : Mask)
    (d : Nat) (f : Frame) : Frame × Array Int :=
  if cfg.shortSeed then shortSeed rows ws w d f else seedRay rows ws w d 24 f 0 #[]

def outer (cfg : Params) (rows : Array Row) (lim : Nat) : Nat → Solver
  | 0, _, _, _, f => (none,f)
  | n + 1, w, d, G, f =>
    let (ans, f) := if lim = 0 then (none, f) else solve rows w d lim f
    match ans with
    | some l => (some l, f)
    | none =>
      let ws := (bits rows.size w).map fun p => (p, rows.getD p default)
      let orbit := Array.ofFn fun p : Fin rows.size =>
        G.foldl (fun m g => m.set (g.tab.getD p.val p.val)) ((⟨0, 0, 0⟩ : Mask).set p.val)
      let e : Env := ⟨rows, ws, w, ws.length, d, G, G.length, 80 ≤ G.length, orbit⟩
      let (f, x) := firstRay cfg rows ws w d f
      match zeroSet x ws ⟨0, 0, 0⟩ with
      | none => (none, f)
      | some z => if d < 2 || x.size ≠ 37 || z == w then (none, f) else
        (walk cfg e (enum rows 3000000 n) (e.G.map attach) f cfg.batches
          (e.note (St.empty rows.size) z fun _ => x),f)

def visitBatch (cfg : Params) (data : Array (Array Int)) (find : Array Int → Option (Nat × Signed)) (x : Array Int)
    (lim : Nat) (auts : List Signed) : Option (Nat × List Signed) :=
  if !isPoint x then none else
  let tight := (codes.filter fun q => ev x q.row == 0).toArray
  let rows := tight.map Code.row
  if 192 < rows.size then none else
  let w := firstMask rows.size
  let G := auts.map fun s => Sym.make (rowTable tight s)
  if !(auts.all fun s => s.ok && tableOk tight rows s (rowTable tight s)) ||
      !(G.all fun g => g.ok && g.act w == w) then none else
  match (outer cfg rows lim 40 w 36 G Frame.init).1 with
  | none => none
  | some items =>
    let off := codes.filterMap fun q => let v := ev x q.row; if v = 0 then none else some (v, q.row)
    let ws := (List.range rows.size).map fun p => (p, rows.getD p default)
    (cover data find x off ws items []).map fun l => (items.length, l)


#print axioms candidate_eq
#print axioms parallel_eq
end NineSites.Topo.Front
