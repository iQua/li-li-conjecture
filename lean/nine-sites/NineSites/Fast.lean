import NineSites.Swift

set_option autoImplicit false

/-!
# Neighbors of a listed point, with the quicker traversal

Core Lean only. `visitWith` is `visit` with any program that lists the rays of a cone. Together
with `list` it gives `quickVisit`.
-/
namespace NineSites.Topo

/-- `visit` with the program `prog` in place of `enum`. -/
def visitWith (prog : Array Row → Solver) (data : Array (Array Int))
    (find : Array Int → Option (Nat × Signed)) (x : Array Int) (auts : List Signed) :
    Option (Nat × List Signed) :=
  if !isPoint x then none else
  let tight := (codes.filter fun q => ev x q.row == 0).toArray
  let rows := tight.map Code.row
  if 192 < rows.size then none else
  let w := firstMask rows.size
  let G := auts.map fun s => Sym.make (rowTable tight s)
  if !(auts.all fun s => s.ok && tableOk tight rows s (rowTable tight s)) ||
      !(G.all fun g => g.ok && g.act w == w) then none else
  match (prog rows w 36 G Frame.init).1 with
  | none => none
  | some items =>
    let off := codes.filterMap fun q => let v := ev x q.row; if v = 0 then none else some (v, q.row)
    let ws := (List.range rows.size).map fun p => (p, rows.getD p default)
    (cover data find x off ws items []).map fun l => (items.length, l)

/-- Enumerate the neighbors of `x` with the quicker traversal and find them in the list. -/
def quickVisit (L : Limits) (data : Array (Array Int)) (find : Array Int → Option (Nat × Signed))
    (x : Array Int) (auts : List Signed) : Option (Nat × List Signed) :=
  visitWith (fun rows => list L rows true 40) data find x auts

/-- The neighbors of `x` have been found in the list by one of the two programs. -/
def Visited (data : Array (Array Int)) (x : Array Int) : Prop :=
  ∃ find auts r, (∃ lim, visit data find x lim auts = some r) ∨ ∃ L, quickVisit L data find x auts = some r

end NineSites.Topo
