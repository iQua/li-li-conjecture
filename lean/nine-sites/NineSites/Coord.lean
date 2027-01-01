import NineSites.Enum

set_option autoImplicit false

/-!
# Rows and vectors in coordinates

Core Lean only. A symmetric matrix with constant diagonal is stored as an array: the diagonal
entry comes first and the entry at `i < j` has position `1 + j (j - 1) / 2 + i`.
-/
namespace NineSites.Topo

@[inline] def entry (i j : Nat) : Nat := 1 + j * (j - 1) / 2 + i

/-- Positions of the three entries of a row, and its two signs. -/
structure Row where
  p : Nat
  q : Nat
  s : Nat
  b : Bool
  c : Bool
deriving Inhabited

@[inline] def ev (x : Array Int) (r : Row) : Int :=
  let u := x.getD r.p 0
  let v := x.getD r.q 0
  let w := x.getD r.s 0
  x.getD 0 0 + (if r.b then -u else u) + (if r.c then -v else v) + (if r.b == r.c then w else -w)

abbrev RowIx (n : Nat) :=
  {q : Fin n × Fin n × Fin n × Bool × Bool // q.1 < q.2.1 ∧ q.2.1 < q.2.2.1}

def enc {n : Nat} (q : RowIx n) : Row :=
  ⟨entry q.1.1 q.1.2.1, entry q.1.1 q.1.2.2.1, entry q.1.2.1 q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2⟩

/-- Zero set of `x` among the rows of a list, starting with position `r`. -/
def zeros (x : Array Int) : List Row → Nat → Mask → Mask
  | [], _, m => m
  | q :: l, r, m => zeros x l (r + 1) (if ev x q = 0 then m.set r else m)

/-- `x` is positive on row `i` of the list and zero on the others. -/
def dual (x : Array Int) (i : Nat) : List Row → Nat → Bool
  | [], _ => true
  | q :: l, r => (if r = i then decide (0 < ev x q) else decide (ev x q = 0)) && dual x i l (r + 1)

/-- The rays of the cone given by the rows in `front`, from a dual family. -/
def base (front rest : List Row) : List (Array Int) → Nat → Option (List Ray)
  | [], _ => some []
  | x :: l, i =>
    if dual x i front 0 then
      match base front rest l (i + 1) with
      | some t => some (⟨zeros x front 0 ⟨0, 0, 0⟩, rest.map (ev x)⟩ :: t)
      | none => none
    else none

/-- All rays, by insertion of the rows in `rest`. -/
def rays (front rest : List Row) (xs : List (Array Int)) : Option (List Ray) :=
  if xs.length = front.length ∧ front.length + rest.length ≤ 192 then
    match base front rest xs 0 with
    | some l => some (insertAll front.length rest.length front.length l)
    | none => none
  else none

end NineSites.Topo
