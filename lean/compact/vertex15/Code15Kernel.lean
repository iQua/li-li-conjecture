import Std

namespace Code15Kernel

def xb (a b : Bool) : Bool := Bool.xor a b

theorem xb_zero_l (b : Bool) : xb false b = b := by
  cases b <;> rfl
theorem xb_zero_r (b : Bool) : xb b false = b := by
  cases b <;> rfl
private theorem xb_assoc (a b c : Bool) : xb (xb a b) c = xb a (xb b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xb_swap (a b c : Bool) : xb a (xb b c) = xb b (xb a c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xb_cancel (a b : Bool) : xb a (xb a b) = b := by
  cases a <;> cases b <;> rfl

/-- XOR expressions over bit variables. -/
inductive E where
  | var : Nat → E
  | sum : E → E → E

def ev (env : Nat → Bool) : E → Bool
  | .var n => env n
  | .sum a b => xb (ev env a) (ev env b)

def evList (env : Nat → Bool) : List Nat → Bool
  | [] => false
  | n :: ns => xb (env n) (evList env ns)

def toggle (n : Nat) : List Nat → List Nat
  | [] => [n]
  | k :: ks => if n = k then ks else k :: toggle n ks

def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | n :: ns, ys => toggle n (merge ns ys)

/-- The set of variables of an XOR expression, with repetitions cancelled. -/
def norm : E → List Nat
  | .var n => [n]
  | .sum a b => merge (norm a) (norm b)

private theorem ev_toggle (env : Nat → Bool) (n : Nat) (xs : List Nat) :
    evList env (toggle n xs) = xb (env n) (evList env xs) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : n = k
    · subst k
      simp only [toggle, if_pos rfl, evList]
      exact (xb_cancel _ _).symm
    · simp only [toggle, if_neg h, evList, ih]
      exact xb_swap _ _ _

private theorem ev_merge (env : Nat → Bool) (xs ys : List Nat) :
    evList env (merge xs ys) = xb (evList env xs) (evList env ys) := by
  induction xs with
  | nil =>
    simp only [merge, evList, xb_zero_l]
  | cons n ns ih =>
    simp only [merge, ev_toggle, ih, evList]
    exact (xb_assoc _ _ _).symm

theorem ev_norm (env : Nat → Bool) (e : E) :
    evList env (norm e) = ev env e := by
  induction e with
  | var n => simp only [norm, evList, ev, xb_zero_r]
  | sum a b ha hb => simp only [norm, ev_merge, ha, hb, ev]

/-- An element x0 + x1 z of F4 = F2[z]/(z^2+z+1), as a pair of bit expressions. -/
abbrev F4E := E × E
def a4 (a b : F4E) : F4E := (.sum a.1 b.1, .sum a.2 b.2)
/-- multiplication by z -/
def m2 (a : F4E) : F4E := (a.2, .sum a.1 a.2)
/-- multiplication by z + 1 -/
def m3 (a : F4E) : F4E := (.sum a.1 a.2, a.1)
/-- message k occupies bits 2k and 2k+1 -/
def mkIn (i : Nat) : F4E := (.var (2*i), .var (2*i+1))

def nPair (p : F4E) : List Nat × List Nat := (norm p.1, norm p.2)
def ePair (env : Nat → Bool) (p : F4E) : Bool × Bool := (ev env p.1, ev env p.2)
def eNPair (env : Nat → Bool) (p : List Nat × List Nat) : Bool × Bool :=
  (evList env p.1, evList env p.2)

theorem sound_each (env : Nat → Bool) (p : F4E) :
    eNPair env (nPair p) = ePair env p := by
  simp only [eNPair, nPair, ePair, ev_norm]

theorem sound_all (env : Nat → Bool) (ps : List F4E) :
    ps.map (ePair env) = (ps.map nPair).map (eNPair env) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, sound_each, ih]

/-- Bits of the 11 messages: message k is (x k, y k). -/
def env22 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 x10 y10 : Bool) : Nat → Bool
  | 0 => x0
  | 1 => y0
  | 2 => x1
  | 3 => y1
  | 4 => x2
  | 5 => y2
  | 6 => x3
  | 7 => y3
  | 8 => x4
  | 9 => y4
  | 10 => x5
  | 11 => y5
  | 12 => x6
  | 13 => y6
  | 14 => x7
  | 15 => y7
  | 16 => x8
  | 17 => y8
  | 18 => x9
  | 19 => y9
  | 20 => x10
  | 21 => y10
  | _ => false

end Code15Kernel

#print axioms Code15Kernel.ev_norm
#print axioms Code15Kernel.sound_all
