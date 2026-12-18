import SixCodeData
import Std
namespace SixCode
abbrev Term := Nat × Nat
abbrev Stream := Nat → Bool
abbrev Inputs := Nat → Stream

def xb (a b : Bool) : Bool := Bool.xor a b
theorem xb_zero_l (b : Bool) : xb false b = b := by cases b <;> rfl
theorem xb_zero_r (b : Bool) : xb b false = b := by cases b <;> rfl
theorem xb_assoc (a b c : Bool) : xb (xb a b) c = xb a (xb b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem xb_swap (a b c : Bool) : xb a (xb b c) = xb b (xb a c) := by cases a <;> cases b <;> cases c <;> rfl
theorem xb_cancel (a b : Bool) : xb a (xb a b) = b := by cases a <;> cases b <;> rfl
theorem xb_eq_zero (a b : Bool) (h : xb a b = false) : a = b := by cases a <;> cases b <;> (first | rfl | contradiction)

def sh (x : Stream) (k t : Nat) : Bool := if k ≤ t then x (t-k) else false
theorem sh_zero (x : Stream) (t : Nat) : sh x 0 t = x t := by simp [sh]
theorem sh_const (k t : Nat) : sh (fun _ => false) k t = false := by simp [sh]
theorem sh_add (x : Stream) (a b t : Nat) : sh (fun s => sh x b s) a t = sh x (a+b) t := by
  by_cases h : a ≤ t
  · by_cases j : b ≤ t-a
    · have k : a+b ≤ t := by omega
      have e : t-a-b = t-(a+b) := by omega
      simp [sh,h,j,k,e]
    · have k : ¬ a+b ≤ t := by omega
      simp [sh,h,j,k]
  · have k : ¬ a+b ≤ t := by omega
    simp [sh,h,k]
theorem sh_xor (x y : Stream) (k t : Nat) : sh (fun s => xb (x s) (y s)) k t = xb (sh x k t) (sh y k t) := by
  by_cases h : k ≤ t <;> simp [sh,h,xb_zero_l]

def ev (x : Inputs) : List Term → Stream
  | [], _ => false
  | (j,k) :: rest, t => xb (sh (x j) k t) (ev x rest t)
def toggle (p : Term) : List Term → List Term
  | [] => [p]
  | q :: qs => if p=q then qs else q :: toggle p qs
def merge : List Term → List Term → List Term
  | [], q => q
  | p :: ps, q => toggle p (merge ps q)

theorem ev_toggle (x : Inputs) (p : Term) (ys : List Term) (t : Nat) :
    ev x (toggle p ys) t = xb (sh (x p.1) p.2 t) (ev x ys t) := by
  induction ys with
  | nil => cases p <;> rfl
  | cons q ys ih =>
    by_cases h : p=q
    · subst q
      cases p
      simp only [toggle, if_pos rfl, ev]
      exact (xb_cancel _ _).symm
    · cases p
      cases q
      simp only [toggle, if_neg h, ev, ih]
      exact xb_swap _ _ _
theorem ev_merge (x : Inputs) (ps qs : List Term) (t : Nat) :
    ev x (merge ps qs) t = xb (ev x ps t) (ev x qs t) := by
  induction ps with
  | nil => simp only [merge, ev, xb_zero_l]
  | cons p ps ih =>
    cases p
    simp only [merge, ev_toggle, ih, ev]
    exact (xb_assoc _ _ _).symm
theorem ev_eq_of_merge_nil (x : Inputs) (ps qs : List Term) (t : Nat)
    (h : merge ps qs = []) : ev x ps t = ev x qs t := by
  apply xb_eq_zero
  rw [← ev_merge, h]
  rfl

def shifted (k : Nat) (ps : List Term) : List Term := ps.map (fun p => (p.1,k+p.2))
theorem ev_shifted (x : Inputs) (k t : Nat) (ps : List Term) :
    ev x (shifted k ps) t = sh (ev x ps) k t := by
  induction ps with
  | nil => symm; exact sh_const _ _
  | cons p ps ih =>
    cases p with
    | mk j d =>
      simp only [shifted, List.map_cons, ev]
      change xb (sh (x j) (k+d) t) (ev x (shifted k ps) t) =
        sh (fun s => xb (sh (x j) d s) (ev x ps s)) k t
      rw [ih, sh_xor, sh_add]

def substitution (rows : Nat → List Term) : List Term → List Term
  | [] => []
  | (u,k) :: rest => merge (shifted k (rows u)) (substitution rows rest)
theorem substitution_sound (x : Inputs) (rows : Nat → List Term) (ts : List Term) (t : Nat) :
    ev x (substitution rows ts) t = ev (fun v => ev x (rows v)) ts t := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    cases a
    simp only [substitution, ev_merge, ev_shifted, ih, ev]

def row (v : Nat) : List Term := (transfer[v]?).getD []
def original (v : Nat) : List Tap := (taps[v]?).getD []
-- Clear at most one factor (1+D^9) in the equation for a gate.
-- Clearing a gate adds its own previous output at lag 9; this is local state.
def termExpansion (clear : Bool) (p : Tap) : List Term :=
  let a := p.source
  let k := p.delay
  if p.exponent = -1 then [(a,k)]
  else if p.exponent = 0 then
    if clear then [(a,k),(a,k+9)] else [(a,k)]
  else
    if clear then [(a,k),(a,k+18)] else [(a,k),(a,k+9)]
def gate (v : Nat) : List Term :=
  let ts := original v
  let clear := ts.any (fun p => p.exponent == -1)
  (if clear then [(v,9)] else []) ++ ts.flatMap (termExpansion clear)
def endAt (j : Nat) := (ends[j]?).getD 999
def delayAt (j : Nat) := (delays[j]?).getD 999
def checkInput (v : Fin 12) : Bool := (merge (row v.val) [(v.val,0)]).isEmpty
def checkGate (w : Fin 94) : Bool :=
  let v := w.val+12
  (merge (row v) (substitution row (gate v))).isEmpty
def checkOutput (j : Fin 12) : Bool :=
  (merge (row (endAt j.val)) [(j.val, delayAt j.val)]).isEmpty

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inputCert : ∀ j : Fin 12, checkInput j = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem gateCert : ∀ w : Fin 94, checkGate w = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem outputCert : ∀ j : Fin 12, checkOutput j = true := by decide

theorem nil_of_empty {xs : List Term} (h : xs.isEmpty = true) : xs = [] := by
  cases xs <;> (first | rfl | contradiction)

def encode (x : Inputs) (v : Nat) : Stream := ev x (row v)
theorem nativeInput (x : Inputs) (j : Fin 12) (t : Nat) :
    encode x j.val t = x j.val t := by
  have h := ev_eq_of_merge_nil x _ _ t (nil_of_empty (inputCert j))
  simpa [encode,ev,sh_zero,xb_zero_r] using h
theorem gateCorrect (x : Inputs) (w : Fin 94) (t : Nat) :
    encode x (w.val+12) t = ev (encode x) (gate (w.val+12)) t := by
  calc
    encode x (w.val+12) t = ev x (substitution row (gate (w.val+12))) t :=
      ev_eq_of_merge_nil x _ _ t (nil_of_empty (gateCert w))
    _ = ev (encode x) (gate (w.val+12)) t := substitution_sound x row _ t
theorem zeroError (x : Inputs) (j : Fin 12) (t : Nat) :
    encode x (endAt j.val) t = sh (x j.val) (delayAt j.val) t := by
  have h := ev_eq_of_merge_nil x _ _ t (nil_of_empty (outputCert j))
  simpa [encode,ev,xb_zero_r] using h

def pastChecked (w : Fin 94) : Bool :=
  (gate (w.val+12)).all (fun (u,k) => decide (u < 106 ∧ 0 < k))
theorem allPast : ∀ w : Fin 94, pastChecked w = true := by decide

def finiteInput (x : Inputs) (j t : Nat) : Bool := if t < 1974 then x j t else false
theorem greatestOutputDelay : ∀ j : Fin 12, delayAt j.val ≤ 47 := by decide
theorem decodeIn2021 (x : Inputs) (j : Fin 12) (t : Fin 1974) :
    delayAt j.val + t.val < 2021 ∧
    encode (finiteInput x) (endAt j.val) (delayAt j.val + t.val) = x j.val t.val := by
  have h := greatestOutputDelay j
  have ht := t.isLt
  constructor
  · omega
  · rw [zeroError]
    have he : delayAt j.val + t.val - delayAt j.val = t.val := by omega
    simp [sh,finiteInput,he,ht]

end SixCode
#print axioms SixCode.gateCert
#print axioms SixCode.gateCorrect
#print axioms SixCode.decodeIn2021

