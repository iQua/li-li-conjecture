import ParallelMasks

namespace ParallelMasks
open NineSites.Topo

/-- A candidate has a zero set and an as yet unevaluated coordinate vector. -/
structure Pending where
  z : Mask
  value : Unit → Array Int
  normal : Mask × Nat

def plan (e : Env) (x : Array Int) (v : Int) (p : Nat) (r : Row)
    (xs : List (Int × Nat × Row)) (item : Item) : Pending :=
  let (z,t) := item
  let (a,c,m) := ratio t xs (ev t r) v ((⟨0,0,0⟩ : Mask).set p)
  let w := z.join m
  ⟨w, fun _ => join (-a) c t x, canon e.G w⟩

def insertPlan (e : Env) (s : St) (q : Pending) : St :=
  if s.known.contains q.z then s
  else if e.big then
    let (c,k) := q.normal
    if s.known.contains c then s else e.add s q.z (q.value ()) (e.order / max k 1) [c]
  else
    let l := e.images q.z
    e.add s q.z (q.value ()) l.length l

theorem fold_eq (e : Env) (x : Array Int) (v : Int) (p : Nat) (r : Row)
    (xs : List (Int × Nat × Row)) (items : List Item) (s : St) :
    (items.map (plan e x v p r xs)).foldl (insertPlan e) s =
      e.visit x v p r xs items s := by
  induction items generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨z,t⟩
    rw [List.map_cons, List.foldl_cons, ih, Env.visit]
    rfl

def parVisit (k : Nat) (e : Env) (x : Array Int) (v : Int) (p : Nat) (r : Row)
    (xs : List (Int × Nat × Row)) (items : List Item) (s : St) : St :=
  if e.big && items.length > k then
    (parallelMap (plan e x v p r xs) (divide k items.length items)).foldl (insertPlan e) s
  else e.visit x v p r xs items s

theorem parVisit_eq (k : Nat) : parVisit k = Env.visit := by
  funext e x v p r xs items s
  unfold parVisit
  split
  · rw [parallelMap_eq, divide_flat, fold_eq]
  · rfl

#print axioms parVisit_eq
end ParallelMasks
