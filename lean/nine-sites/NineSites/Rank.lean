import NineSites.Match

set_option autoImplicit false

/-!
# Exact ranks

Core Lean only. Integral elimination on the coefficient vectors of rows. `elim` stops when the
rank reaches a bound.
-/
namespace NineSites.Topo

/-- The coefficients of a row. The constant term has position 36, so that it is eliminated last. -/
def Row.vec (r : Row) : Array Int :=
  (((Array.replicate 37 (0 : Int)).set! (r.p - 1) (if r.b then -1 else 1)).set! (r.q - 1)
    (if r.c then -1 else 1)).set! (r.s - 1) (if r.b == r.c then 1 else -1) |>.set! 36 1

/-- A pivot row: the entry at the pivot and the nonzero entries after it. -/
structure Piv where
  a : Int
  l : List (Nat × Int)
deriving Inhabited

/-- The nonzero entries in the positions `c, …, c + n - 1`. -/
def entries (v : Array Int) : Nat → Nat → List (Nat × Int)
  | 0, _ => []
  | n + 1, c => let q := v.getD c 0
    if q = 0 then entries v n (c + 1) else (c, q) :: entries v n (c + 1)

/-- Subtract `b` times a sparse vector. -/
def subtract (b : Int) : List (Nat × Int) → Array Int → Array Int
  | [], v => v
  | (i, q) :: l, v => subtract b l (v.modify i (· - b * q))

/-- Reduce a vector by the pivot rows in `T`. The answer is a new pivot row, or nothing if the
vector becomes zero. -/
def reduce (T : Array Piv) : Nat → Nat → Array Int → Option (Nat × Piv)
  | 0, _, _ => none
  | n + 1, c, v =>
    let b := v.getD c 0
    if b = 0 then reduce T n (c + 1) v
    else
      let p := T.getD c ⟨0, []⟩
      if p.a = 0 then some (c, ⟨b, entries v n (c + 1)⟩)
      else if p.a = 1 then reduce T n (c + 1) (subtract b p.l (v.setIfInBounds c 0))
      else if b % p.a = 0 then
        reduce T n (c + 1) (subtract (b / p.a) p.l (v.setIfInBounds c 0))
      else
        let g : Int := Int.gcd p.a b
        reduce T n (c + 1) (subtract (b / g) p.l ((v.map (p.a / g * ·)).setIfInBounds c 0))

/-- Insert the vectors with positions `p, …, p + f - 1` in `m`. Stop when there are `k` pivots. -/
def elim (vs : Array (Array Int)) (m : Mask) (k : Nat) :
    Nat → Nat → Array Piv → Nat → Option (Array Piv × Nat)
  | 0, _, T, n => some (T, n)
  | f + 1, p, T, n =>
    if m.has p then
      match reduce T 37 0 (vs.getD p #[]) with
      | none => elim vs m k f (p + 1) T n
      | some (c, v) => if k ≤ n + 1 then none else elim vs m k f (p + 1) (T.setIfInBounds c v) (n + 1)
    else elim vs m k f (p + 1) T n

def noPivots : Array Piv := Array.replicate 37 ⟨0, []⟩

/-- The rank of the vectors in `m` is less than `k`. -/
def lowRank (vs : Array (Array Int)) (m : Mask) (k : Nat) : Bool :=
  (elim vs m k vs.size 0 noPivots 0).isSome

/-- The rank of the vectors in `m` is at least `k`. -/
def highRank (vs : Array (Array Int)) (m : Mask) (k : Nat) : Bool :=
  match elim vs m 1000 vs.size 0 noPivots 0 with
  | some (_, n) => k ≤ n
  | none => false

end NineSites.Topo
