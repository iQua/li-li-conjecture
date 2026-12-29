import Mathlib

/-!
# Undirected networks, fractional routing and network codes

This file contains all definitions that the theorem statements depend on.

* `Net V E` is an undirected graph with vertex set `V` and edge set `E`.
* `Sess V J` lists the terminal pairs of the sessions.
* `Routable` says that a traffic vector can be split over simple paths within given
  edge capacities. The two directions of an edge share its capacity.
* `Code` is a network code with a fixed schedule and zero error over an arbitrary
  alphabet. Every transmitted symbol is an arbitrary function of what its sender
  knows from its own messages and from earlier transmissions.
-/

open Finset

namespace PlanarGap

variable {V E J : Type}

/-- An undirected (multi)graph. Each edge has two ends. -/
structure Net (V E : Type) where
  ends : E → V × V

/-- The edge `e` joins `a` and `b`, in either orientation. -/
def Net.Joins (N : Net V E) (e : E) (a b : V) : Prop :=
  N.ends e = (a, b) ∨ N.ends e = (b, a)

/-- Source and destination of every session. -/
structure Sess (V J : Type) where
  src : J → V
  dst : J → V

/-! ### Paths -/

/-- `p` lists the edges of a walk from `a` to `b`, each with the vertex that it leads to. -/
def Net.IsWalk (N : Net V E) : V → List (E × V) → V → Prop
  | a, [], b => a = b
  | a, x :: p, b => N.Joins x.1 a x.2 ∧ N.IsWalk x.2 p b

/-- The vertices visited by a walk that starts in `a`. -/
def verts (a : V) (p : List (E × V)) : List V := a :: p.map Prod.snd

/-- A simple path from `a` to `b`. -/
def Net.IsPath (N : Net V E) (a : V) (p : List (E × V)) (b : V) : Prop :=
  N.IsWalk a p b ∧ (verts a p).Nodup

/-- How often the walk `p` uses the edge `e`. -/
def load [DecidableEq E] (p : List (E × V)) (e : E) : ℕ := (p.map Prod.fst).count e

/-! ### Fractional routing -/

/-- One part of a routing: a session, a path and the amount of traffic on it. -/
structure Part (V E J : Type) where
  sess : J
  path : List (E × V)
  amount : ℝ

/-- Total traffic of session `j` in a list of parts. -/
def served [DecidableEq J] (R : List (Part V E J)) (j : J) : ℝ :=
  (R.map fun x => if x.sess = j then x.amount else 0).sum

/-- Total load of the edge `e`, counting both directions. -/
def used [DecidableEq E] (R : List (Part V E J)) (e : E) : ℝ :=
  (R.map fun x => (load x.path e : ℝ) * x.amount).sum

/-- The traffic `z` can be routed fractionally within the capacities `C`. -/
def Routable [DecidableEq E] [DecidableEq J] (N : Net V E) (S : Sess V J)
    (C : E → ℝ) (z : J → ℝ) : Prop :=
  ∃ R : List (Part V E J),
    (∀ x ∈ R, 0 ≤ x.amount ∧ N.IsPath (S.src x.sess) x.path (S.dst x.sess)) ∧
    (∀ j, z j ≤ served R j) ∧ (∀ e, used R e ≤ C e)

/-- Routing serves every session `j` at rate `r * w j`. -/
def RouteRate [DecidableEq E] [DecidableEq J] (N : Net V E) (S : Sess V J)
    (C : E → ℝ) (w : J → ℝ) (r : ℝ) : Prop :=
  Routable N S C (fun j => r * w j)

/-! ### Network codes -/

/-- Labels of the source symbols if session `j` sends `v j` symbols. -/
abbrev Sym (v : J → ℕ) := Σ j : J, Fin (v j)

/-- A code with a fixed schedule and zero error over the alphabet `A`.

`ι` is the finite set of transmissions. Transmission `i` sends the symbol `val i x` over
`edge i` from `tx i` to `rx i` in round `time i`, where `x` is the vector of all messages.
Schedule and directions do not depend on `x`.

`causal` says that the symbol is a function of the messages at the sender and of the symbols
that the sender received in earlier rounds. `decode` says that each destination can compute
its messages from its own messages and from everything that it received. -/
structure Code (N : Net V E) (S : Sess V J) (A : Type) (v : J → ℕ) where
  ι : Type
  fin : Fintype ι
  edge : ι → E
  tx : ι → V
  rx : ι → V
  joins : ∀ i, N.Joins (edge i) (tx i) (rx i)
  time : ι → ℕ
  val : ι → (Sym v → A) → A
  causal : ∀ i x y, (∀ m : Sym v, S.src m.1 = tx i → x m = y m) →
    (∀ k, rx k = tx i → time k < time i → val k x = val k y) → val i x = val i y
  decode : ∀ (m : Sym v) x y, (∀ m' : Sym v, S.src m'.1 = S.dst m.1 → x m' = y m') →
    (∀ k, rx k = S.dst m.1 → val k x = val k y) → x m = y m

attribute [instance] Code.fin

/-- Number of transmissions on the edge `e`, in both directions together. -/
def Code.count [DecidableEq E] {N : Net V E} {S : Sess V J} {A : Type} {v : J → ℕ}
    (P : Code N S A v) (e : E) : ℕ := (univ.filter fun i => P.edge i = e).card

/-- Coding serves every session `j` at rate `r * w j` for capacities `C`: some code over a finite
alphabet with at least two symbols uses at most `T * C e` transmissions on every edge and delivers
at least `T * r * w j` symbols to every session. `T` may be any positive number.

For integral capacities, `Rounds.lean` proves that this gives the same supremum as codes that run
for `T` rounds with at most `C e` transmissions on `e` in each round. -/
def CodeRate [DecidableEq E] (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ) (r : ℝ) :
    Prop :=
  ∃ (q : ℕ) (v : J → ℕ) (P : Code N S (Fin q) v) (T : ℝ), 2 ≤ q ∧ 0 < T ∧
    (∀ e, (P.count e : ℝ) ≤ T * C e) ∧ (∀ j, T * (r * w j) ≤ v j)

/-- Coding gain: some code beats every fractional routing. -/
def Gain [DecidableEq E] [DecidableEq J] (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ) :
    Prop :=
  ∃ r, CodeRate N S C w r ∧ ∀ r', RouteRate N S C w r' → r' < r

end PlanarGap
