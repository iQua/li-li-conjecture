import Std

namespace Code21Kernel

def xb (a b : Bool) : Bool := Bool.xor a b

private theorem xb_zero_l (b : Bool) : xb false b = b := by
  cases b <;> rfl
private theorem xb_zero_r (b : Bool) : xb b false = b := by
  cases b <;> rfl
private theorem xb_assoc (a b c : Bool) : xb (xb a b) c = xb a (xb b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xb_swap (a b c : Bool) : xb a (xb b c) = xb b (xb a c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xb_cancel (a b : Bool) : xb a (xb a b) = b := by
  cases a <;> cases b <;> rfl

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

private theorem ev_norm (env : Nat → Bool) (e : E) :
    evList env (norm e) = ev env e := by
  induction e with
  | var n => simp only [norm, evList, ev, xb_zero_r]
  | sum a b ha hb => simp only [norm, ev_merge, ha, hb, ev]

abbrev F4E := E × E
def a4 (a b : F4E) : F4E := (.sum a.1 b.1, .sum a.2 b.2)
def m2 (a : F4E) : F4E := (a.2, .sum a.1 a.2)
def m3 (a : F4E) : F4E := (.sum a.1 a.2, a.1)
def mkIn (i : Nat) : F4E := (.var (2*i), .var (2*i+1))

def outputs : List F4E :=
  let i1 := mkIn 0
  let i2 := mkIn 1
  let i3 := mkIn 2
  let i4 := mkIn 3
  let i5 := mkIn 4
  let i6 := mkIn 5
  let i7 := mkIn 6
  let i8 := mkIn 7
  let i9 := mkIn 8
  let w5 := a4 (m3 i2) (m2 i3)
  let w6 := a4 (a4 i1 i2) i3
  let w7 := a4 (a4 i1 (m3 i2)) (m3 i3)
  let w8 := a4 (m3 i4) w6
  let w10 := a4 i4 w6
  let w2 := a4 (m2 w5) (m3 i7)
  let w37 := a4 (m3 w5) (m3 i7)
  let w12 := a4 (m2 w10) i6
  let w13 := a4 (m3 w10) i6
  let w15 := a4 w8 (m3 i9)
  let w17 := a4 w8 i9
  let w27 := a4 w12 i8
  let w4 := a4 (m3 w12) i8
  let w36 := a4 (a4 (m3 w2) i5) (m3 w4)
  let w33 := a4 (a4 w2 (m2 i5)) (m3 w4)
  let w38 := a4 (m3 w2) (m3 i5)
  let w19 := a4 w15 (m3 w36)
  let w21 := a4 w15 (m2 w36)
  let w34 := a4 (m3 w7) (m3 w13)
  let w23 := a4 (a4 (m3 w7) w13) (m2 w19)
  let w24 := a4 (a4 (m3 w7) w13) w19
  let w26 := a4 w24 (m3 w17)
  let w28 := a4 (m3 w24) w17
  let w29 := a4 (m2 w37) (m3 w23)
  let w22 := a4 w37 (m3 w23)
  let w35 := a4 (m3 w28) (m3 w21)
  let w30 := a4 (m2 w28) w21
  let w25 := a4 (m3 w27) w29
  let w18 := a4 w27 (m3 w29)
  let o3 := a4 (a4 w38 w30) (m3 w25)
  let w14 := a4 (a4 (m2 w38) w30) (m3 w25)
  let w20 := a4 (m3 w30) (m3 w25)
  let w16 := a4 (m3 w20) (m2 w22)
  let w32 := a4 w20 w22
  let w1 := a4 (a4 w32 w33) w34
  let o4 := a4 (a4 w32 w33) (m2 w34)
  let w3 := a4 w32 (m2 w33)
  let w9 := a4 (m2 w16) (m3 w18)
  let o9 := a4 w16 w18
  let o1 := a4 w1 w35
  let o6 := a4 w1 (m2 w35)
  let w31 := a4 (m2 w26) (m2 w3)
  let o8 := a4 (m2 w26) w3
  let w11 := a4 w31 w14
  let o7 := a4 (m2 w31) (m3 w14)
  let o5 := a4 (m2 w9) (m2 w11)
  let o2 := a4 (m2 w9) (m3 w11)
  [o1, o2, o3, o4, o5, o6, o7, o8, o9]

def nPair (p : F4E) : List Nat × List Nat := (norm p.1, norm p.2)
def ePair (env : Nat → Bool) (p : F4E) : Bool × Bool := (ev env p.1, ev env p.2)
def eNPair (env : Nat → Bool) (p : List Nat × List Nat) : Bool × Bool :=
  (evList env p.1, evList env p.2)

private theorem sound_each (env : Nat → Bool) (p : F4E) :
    eNPair env (nPair p) = ePair env p := by
  simp only [eNPair, nPair, ePair, ev_norm]

private theorem sound_all (env : Nat → Bool) (ps : List F4E) :
    ps.map (ePair env) = (ps.map nPair).map (eNPair env) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, sound_each, ih]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem normalForms : outputs.map nPair =
    [([0], [1]), ([2], [3]), ([4], [5]), ([6], [7]), ([8], [9]), ([10], [11]), ([12], [13]), ([14], [15]), ([16], [17])] := by
  rfl

def deliver (env : Nat → Bool) : List (Bool × Bool) := outputs.map (ePair env)
def env18 (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : Bool) : Nat → Bool
  | 0 => x1
  | 1 => y1
  | 2 => x2
  | 3 => y2
  | 4 => x3
  | 5 => y3
  | 6 => x4
  | 7 => y4
  | 8 => x5
  | 9 => y5
  | 10 => x6
  | 11 => y6
  | 12 => x7
  | 13 => y7
  | 14 => x8
  | 15 => y8
  | 16 => x9
  | 17 => y9
  | _ => false

theorem exactDecode (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : Bool) :
    deliver (env18 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9) =
    [(x1, y1), (x2, y2), (x3, y3), (x4, y4), (x5, y5), (x6, y6), (x7, y7), (x8, y8), (x9, y9)] := by
  unfold deliver
  rw [sound_all, normalForms] <;> simp [eNPair, evList, env18, xb_zero_r]

end Code21Kernel

#print axioms Code21Kernel.normalForms
#print axioms Code21Kernel.exactDecode
