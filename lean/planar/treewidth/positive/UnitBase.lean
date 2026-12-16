import Std

/-!
A small checker for a binary straight-line program on undirected links.
Input labels come first, then the physical transmissions in undirected
edge and slot order, then one local output per demand.
-/

namespace ThreeFansUnit

structure Edge where
  u : Nat
  v : Nat
  cap : Nat
deriving Repr, DecidableEq, Inhabited

structure Demand where
  src : Nat
  dst : Nat
  price : Nat
deriving Repr, DecidableEq, Inhabited

structure Gate where
  stage : Nat
  src : Nat
  dst : Nat
  args : List Nat
  mask : Nat
deriving Repr, DecidableEq, Inhabited

abbrev Table := Nat → Gate

structure Shipment (W : Type) where
  k : Nat
  tail : List Nat
  mass : W

structure Network where
  sites : Nat
  inputs : Nat
  leafStart : Nat
  paidSlots : Nat
  slots : Nat
  cost : Nat
  batches : Nat
  links : List Edge
  demands : Array Demand
  program : Table
  coords : Array (Int × Int)
  potentials : Nat → Nat → Nat
  matching : List (Shipment Nat)

variable (G : Network)

def Network.outputs := G.inputs + G.slots
def Network.size := G.outputs + G.inputs

def port (u v : Nat) : Nat × Nat := (min u v, max u v)
def wireKey (g : Gate) := port g.src g.dst
def edgeKey (e : Edge) := port e.u e.v
def physical (a : Table) := (List.range G.slots).map (fun i => a (G.inputs+i))
def edgeSlots (ls : List Edge) := ls.flatMap fun e => List.replicate e.cap (edgeKey e)

def atLabel (a : Table) (i : Nat) : Gate := a i
def coefs (a : Table) : List Nat → Nat
  | [] => 0
  | i :: is => (atLabel a i).mask ^^^ coefs a is

def localRefs (a : Table) (g : Gate) : Bool :=
  g.args.all (fun j => decide (j < G.outputs ∧ (atLabel a j).dst = g.src ∧
    (atLabel a j).stage < g.stage))

def checkGate (a : Table) (i : Nat) : Bool :=
  let g := atLabel a i
  if i < G.inputs then
    decide (g.stage = 0 ∧ g.mask = 2^i ∧ g.src = g.dst ∧ g.args = [])
  else
    decide (0 < g.stage ∧ g.stage ≤ 11 ∧ (i < G.outputs → g.stage ≤ 10)) &&
      localRefs G a g && decide (coefs a g.args = g.mask)

def terminals (a : Table) (ds : Array Demand) (i : Nat) : Bool :=
  let d := ds.getD i default
  let g := atLabel a (G.outputs+i)
  decide (d.src = (atLabel a i).dst ∧ g.src = d.dst ∧ g.dst = d.dst ∧
    g.mask = 2^i ∧ g.stage = 11 ∧ d.src ≠ d.dst)

def sumBits (f : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: is => f i ^^ sumBits f is

/-- The actual computation ignores the certificate masks entirely. -/
def run (a : Table) (x : Nat → Bool) : Nat → Nat → Bool
  | 0,i => if i < G.inputs then x i else false
  | t+1,i => if i < G.inputs then x i else sumBits (run a x t) (atLabel a i).args

def evalMask (m : Nat) (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => (m.testBit n && x n) ^^ evalMask m x n

theorem mask_zero (x : Nat → Bool) (n : Nat) : evalMask 0 x n = false := by
  induction n <;> simp_all [evalMask]

theorem mask_sum (m k : Nat) (x : Nat → Bool) (n : Nat) :
    evalMask (m ^^^ k) x n = (evalMask m x n ^^ evalMask k x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evalMask, Nat.testBit_xor, ih]
    generalize m.testBit n = u
    generalize k.testBit n = v
    generalize x n = z
    generalize evalMask m x n = p
    generalize evalMask k x n = q
    revert u v z p q
    decide

theorem mask_one (i : Nat) (x : Nat → Bool) (n : Nat) :
    evalMask (2^i) x n = if i < n then x i else false := by
  induction n with
  | zero => simp [evalMask]
  | succ n ih =>
    simp only [evalMask, Nat.testBit_two_pow, ih]
    by_cases h : i = n
    · subst i; simp
    · have he : (i < n+1) = (i < n) := propext (by omega)
      simp [h, he]

theorem evalArgs (a : Table) (x : Nat → Bool) (f : Nat → Bool) (is : List Nat)
    (hyp : ∀ j ∈ is, f j = evalMask (atLabel a j).mask x G.inputs) :
    sumBits f is = evalMask (coefs a is) x G.inputs := by
  induction is with
  | nil => simp [sumBits, coefs, mask_zero]
  | cons i is ih =>
    rw [sumBits, coefs, mask_sum, hyp i (by simp), ih]
    intro j hj; exact hyp j (by simp [hj])

theorem run_exact (a : Table) (x : Nat → Bool)
    (checked : ∀ i < G.size, checkGate G a i = true) (t i : Nat)
    (hi : i < G.size) (ht : (atLabel a i).stage ≤ t) :
    run G a x t i = evalMask (atLabel a i).mask x G.inputs := by
  induction t generalizing i with
  | zero =>
    specialize checked i hi
    by_cases hx : i < G.inputs
    · simp [checkGate, hx] at checked
      simp [run, hx, checked.2.1, mask_one]
    · simp [checkGate, hx] at checked
      have hp := checked.1.1.1
      omega
  | succ t ih =>
    specialize checked i hi
    by_cases hx : i < G.inputs
    · simp [checkGate, hx] at checked
      simp [run, hx, checked.2.1, mask_one]
    · simp [checkGate, hx] at checked
      rw [run, ite_eq_right hx, ← checked.2]
      apply evalArgs
      intro j hj
      have hr := List.all_eq_true.mp checked.1.2 j hj
      simp only [decide_eq_true_eq] at hr
      exact ih j (Nat.lt_of_lt_of_le hr.1 (Nat.le_add_right _ _)) (by omega)

theorem decode (a : Table) (ds : Array Demand)
    (checked : ∀ i < G.size, checkGate G a i = true)
    (ends : ∀ i < G.inputs, terminals G a ds i = true)
    (x : Nat → Bool) (i : Nat) (hi : i < G.inputs) :
    run G a x 11 (G.outputs+i) = x i := by
  have e := ends i hi
  simp only [terminals, decide_eq_true_eq] at e
  rw [run_exact G a x checked 11 _ (by unfold Network.size; omega) (by omega),
    e.2.2.2.1, mask_one, ite_eq_left hi]

end ThreeFansUnit
