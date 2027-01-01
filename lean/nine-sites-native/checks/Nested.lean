import Frontier

/-!
Reuse the frontier scheduler in the recursive fallback. The direct method
has just failed on that mask. The fallback opens its own frontier without
retrying the direct solver at a smaller budget.
-/
namespace NineSites.Topo.Inner
open Front MaskFilter
set_option autoImplicit false

def nestedSeed (rows : Array Row) (ws : List (Nat × Row)) (w : Mask) (d : Nat)
     (f : Frame) : Frame × Array Int := Id.run do
  let mut f := f
  let mut value := 999
  let mut best := #[]
  for i in [1:33] do
    let (g, x) := f.seed rows w d i.toUInt64
    f := g
    if let some z := zeroSet x ws ⟨0, 0, 0⟩ then
      if x.size == 37 && z.count < value && z.count >= d-1 then
        value := z.count
        best := x
        if value <= d+1 then break
  if best.isEmpty then return seedRay rows ws w d 24 f 0 #[]
  return (f,best)


def pick (cfg : Params) (rows : Array Row) (ws : List (Nat × Row)) (w : Mask) (d : Nat)
    (f : Frame) : Frame × Array Int :=
  if d == 36 then firstRay cfg rows ws w d f else nestedSeed rows ws w d f

def settings (cfg : Params) (d : Nat) : Params :=
  if d == 36 then cfg else
  { cfg with width := min cfg.width (if 34 ≤ d then 96 else 24), log := false, batches := 1000000 }

def nested (cfg : Params) (rows : Array Row) : Nat → Nat → Solver
  | 0, _, _, _, _, f => (none,f)
  | n + 1, lim, w, d, G, f =>
    let (ans, f) := if lim = 0 then (none, f) else solve rows w d lim f
    match ans with
    | some l => (some l, f)
    | none =>
      let ws := (bits rows.size w).map fun p => (p, rows.getD p default)
      let orbit := Array.ofFn fun p : Fin rows.size =>
        G.foldl (fun m g => m.set (g.tab.getD p.val p.val)) ((⟨0, 0, 0⟩ : Mask).set p.val)
      let e : Env := ⟨rows, ws, w, ws.length, d, G, G.length, 80 ≤ G.length, orbit⟩
      let (f, x) := pick cfg rows ws w d f
      match zeroSet x ws ⟨0, 0, 0⟩ with
      | none => (none, f)
      | some z => if d < 2 || x.size ≠ 37 || z == w then (none, f) else
        (walk (settings cfg d) e (nested cfg rows n 0) (e.G.map attach) f (settings cfg d).batches
          (e.note (St.empty rows.size) z fun _ => x),f)

def visitNested (cfg : Params) (data : Array (Array Int)) (find : Array Int → Option (Nat × Signed)) (x : Array Int)
    (lim : Nat) (auts : List Signed) : Option (Nat × List Signed) :=
  if !isPoint x then none else
  let tight := (codes.filter fun q => ev x q.row == 0).toArray
  let rows := tight.map Code.row
  if 192 < rows.size then none else
  let w := firstMask rows.size
  let G := auts.map fun s => Sym.make (rowTable tight s)
  if !(auts.all fun s => s.ok && tableOk tight rows s (rowTable tight s)) ||
      !(G.all fun g => g.ok && g.act w == w) then none else
  match (nested cfg rows 40 lim w 36 G Frame.init).1 with
  | none => none
  | some items =>
    let off := codes.filterMap fun q => let v := ev x q.row; if v = 0 then none else some (v, q.row)
    let ws := (List.range rows.size).map fun p => (p, rows.getD p default)
    (cover data find x off ws items []).map fun l => (items.length, l)

end NineSites.Topo.Inner
