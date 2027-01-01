import NineSites.Traverse

/-!
Independent batches of orbit minimizations for the nine-site check.
This module does not enumerate the neighbors of any point.
-/
namespace ParallelMasks
open NineSites.Topo

def divide (k : Nat) : Nat → List α → List (List α)
  | 0, xs => [xs]
  | _+1, [] => []
  | n+1, x :: xs =>
    (x :: xs.take k) :: divide k n (xs.drop k)

theorem divide_flat (k n : Nat) (xs : List α) : (divide k n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => simp [divide]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [divide, ih, List.take_append_drop]

@[noinline] def parallelMap (f : α → β) (blocks : List (List α)) : List β :=
  let tasks := blocks.map fun block => Task.spawn fun _ => block.map f
  (tasks.map Task.get).flatten

theorem parallelMap_eq (f : α → β) (blocks : List (List α)) :
    parallelMap f blocks = blocks.flatten.map f := by
  induction blocks with
  | nil => rfl
  | cons x xs ih =>
    unfold parallelMap at *
    simp only [List.map_cons, List.flatten_cons, List.map_append, Task.spawn] at *
    exact congrArg (fun l => x.map f ++ l) ih

@[noinline] def batch (G : List Sym) (k : Nat) (xs : List Mask) : List (Mask × Nat) :=
  parallelMap (canon G) (divide k xs.length xs)

theorem batch_eq (G : List Sym) (k : Nat) (xs : List Mask) :
    batch G k xs = xs.map (canon G) := by
  rw [batch, parallelMap_eq, divide_flat]

#print axioms batch_eq

end ParallelMasks
