import SixCode

namespace SixCode
def inc (f : Stream) (t : Nat) : Bool := xb (f t) (sh f 9 t)
def selected (c : Bool) (f : Stream) : Stream := if c then inc f else f

private theorem x4 (a b c d : Bool) : xb (xb a b) (xb c d) = xb (xb a c) (xb b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem xb_middle (a b c : Bool) : xb (xb a b) (xb b c) = xb a c := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xb_cancel_l (a b : Bool) : xb (xb a b) a = b := by cases a <;> cases b <;> rfl
private theorem xb_cancel_r (a b : Bool) : xb (xb a b) b = a := by cases a <;> cases b <;> rfl
private theorem xb_self_move (a b c : Bool) (h : xb a b = c) : a = xb b c := by
  rw [← h]
  cases a <;> cases b <;> rfl
private theorem inc_zero (t : Nat) : inc (fun _ => false) t = false := by simp [inc,sh_const,xb_zero_l]
private theorem inc_xor (f g : Stream) (t : Nat) :
    inc (fun i => xb (f i) (g i)) t = xb (inc f t) (inc g t) := by
  simp only [inc,sh_xor]
  exact x4 _ _ _ _
private theorem inc_shift (f : Stream) (d t : Nat) :
    inc (fun i => sh f d i) t = sh (inc f) d t := by
  change xb (sh f d t) (sh (fun i => sh f d i) 9 t) =
    sh (fun i => xb (f i) (sh f 9 i)) d t
  rw [sh_xor, sh_add, sh_add, Nat.add_comm 9 d]
private theorem inc_square (f : Stream) (t : Nat) :
    inc (inc f) t = xb (f t) (sh f 18 t) := by
  change xb (xb (f t) (sh f 9 t)) (sh (fun i => xb (f i) (sh f 9 i)) 9 t) =
    xb (f t) (sh f 18 t)
  rw [sh_xor,sh_add]
  exact xb_middle _ _ _
private theorem xor_congr (a b u : Bool) (h : xb a u = xb b u) : a = b := by
  cases a <;> cases b <;> cases u <;> (first | rfl | contradiction)
private theorem inc_injective_pointwise {f g : Stream} (he : ∀ t, inc f t = inc g t) (t : Nat) :
    f t = g t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    apply xor_congr _ _ (sh f 9 t)
    have hs : sh f 9 t = sh g 9 t := by
      by_cases ht : 9 ≤ t
      · have hlt : t-9 < t := by omega
        simp only [sh, if_pos ht]
        exact ih (t-9) hlt
      · simp [sh,ht]
    have h := he t
    rwa [inc,inc,← hs] at h

def rawTap (f inv : Inputs) (p : Tap) (t : Nat) : Bool :=
  let u := p.source
  let k := p.delay
  if p.exponent = -1 then sh (inv u) k t
  else if p.exponent = 0 then sh (f u) k t
  else sh (inc (f u)) k t

def rawGate (f inv : Inputs) : List Tap → Stream
  | [], _ => false
  | p :: ts, t => xb (rawTap f inv p t) (rawGate f inv ts t)

def clears : List Tap → Bool := fun ts => ts.any (fun p => p.exponent == -1)

private theorem ev_append (f : Inputs) (ps qs : List Term) (t : Nat) :
    ev f (ps ++ qs) t = xb (ev f ps t) (ev f qs t) := by
  induction ps with
  | nil => simp only [List.nil_append,ev,xb_zero_l]
  | cons p ps ih =>
    cases p
    simp only [List.cons_append,ev,ih,xb_assoc]

private theorem selected_xor (c : Bool) (f g : Stream) (t : Nat) :
    selected c (fun i => xb (f i) (g i)) t =
    xb (selected c f t) (selected c g t) := by
  cases c
  · rfl
  · exact inc_xor _ _ _

private theorem tap_sem (f inv : Inputs) (hinv : ∀ u t, inc (inv u) t = f u t)
    (c : Bool) (p : Tap) (hneg : p.exponent = -1 → c = true) (t : Nat) :
    selected c (rawTap f inv p) t = ev f (termExpansion c p) t := by
  by_cases hn : p.exponent = -1
  · have hc := hneg hn
    subst c
    have hr : rawTap f inv p = (fun i => sh (inv p.source) p.delay i) := by
      funext i
      simp [rawTap,hn]
    have hstream : inc (inv p.source) = f p.source := funext (hinv p.source)
    simp [selected,hr,hn,termExpansion,ev,xb_zero_r,inc_shift,hstream]
  · by_cases hz : p.exponent = 0
    · have hr : rawTap f inv p = (fun i => sh (f p.source) p.delay i) := by
        funext i
        simp [rawTap,hn,hz]
      cases c
      · simp [selected,hr,hn,hz,termExpansion,ev,xb_zero_r]
      · simp [selected,hr,hn,hz,termExpansion,ev,xb_zero_r,inc_shift,inc,sh_xor,sh_add]
        rw [Nat.add_comm 9 p.delay]
    · have hr : rawTap f inv p = (fun i => sh (inc (f p.source)) p.delay i) := by
        funext i
        simp [rawTap,hn,hz]
      cases c
      · simp [selected,hr,hn,hz,termExpansion,ev,xb_zero_r,inc,sh_xor,sh_add]
        rw [← inc_shift]
        simp [inc, sh_add, Nat.add_comm 9 p.delay]
      · have hsq : inc (inc (f p.source)) = (fun t => xb (f p.source t) (sh (f p.source) 18 t)) :=
          funext (inc_square (f p.source))
        simp [selected,hr,hn,hz,termExpansion,ev,xb_zero_r,inc_shift,hsq,sh_xor,sh_add]

private theorem taps_sem (f inv : Inputs) (hinv : ∀ u t, inc (inv u) t = f u t)
    (c : Bool) (ts : List Tap) (hneg : ∀ p ∈ ts, p.exponent = -1 → c = true) (t : Nat) :
    selected c (rawGate f inv ts) t = ev f (ts.flatMap (termExpansion c)) t := by
  induction ts with
  | nil => cases c
           · rfl
           · exact inc_zero _
  | cons p ts ih =>
    have hh : ∀ q ∈ ts, q.exponent = -1 → c = true := fun q h => hneg q (List.mem_cons_of_mem _ h)
    have hp := tap_sem f inv hinv c p (hneg p (by simp)) t
    change selected c (fun i => xb (rawTap f inv p i) (rawGate f inv ts i)) t =
      ev f ((termExpansion c p) ++ ts.flatMap (termExpansion c)) t
    rw [selected_xor, hp, ih hh, ev_append]

private theorem detects (ts : List Tap) (p : Tap) (hp : p ∈ ts) (hn : p.exponent = -1) :
    clears ts = true := by
  unfold clears
  rw [List.any_eq_true]
  exact ⟨p,hp,by simp [hn]⟩

theorem cleared_equivalent_to_original (f inv : Inputs)
    (hinv : ∀ u t, inc (inv u) t = f u t) (v : Nat) :
    (∀ t, f v t = ev f (gate v) t) ↔ (∀ t, f v t = rawGate f inv (original v) t) := by
  have hneg := detects (original v)
  have eqSelect := taps_sem f inv hinv (clears (original v)) (original v) hneg
  have hc : clears (original v) = (original v).any (fun p => p.exponent == -1) := rfl
  cases h : clears (original v) with
  | false =>
    rw [h] at eqSelect
    simp [selected] at eqSelect
    simp [gate,←hc,h,←eqSelect]
  | true =>
    have hg (t : Nat) : ev f (gate v) t =
        xb (sh (f v) 9 t) (inc (rawGate f inv (original v)) t) := by
      have e := eqSelect t
      simp [h,selected] at e
      simp [gate,←hc,h,ev,←e]
    constructor
    · intro H t
      apply inc_injective_pointwise (f := f v) (g := rawGate f inv (original v)) _ t
      intro a
      have hh := H a
      rw [hg] at hh
      unfold inc
      rw [hh]
      exact xb_cancel_l _ _
    · intro H t
      rw [hg]
      have he : f v = rawGate f inv (original v) := funext H
      rw [← he]
      unfold inc
      generalize sh (f v) 9 t = b
      generalize f v t = a
      cases a <;> cases b <;> rfl

theorem originalCodeCorrect (x inv : Inputs) (hinv : ∀ u t, inc (inv u) t = encode x u t)
    (w : Fin 94) (t : Nat) :
    encode x (w.val+12) t = rawGate (encode x) inv (original (w.val+12)) t :=
  ((cleared_equivalent_to_original (encode x) inv hinv (w.val+12)).1 (gateCorrect x w)) t

def inverse9 (f : Stream) (t : Nat) : Bool :=
  xb (f t) (if h : 9 ≤ t then inverse9 f (t-9) else false)
termination_by t
decreasing_by omega

theorem inverse9_unfold (f : Stream) (t : Nat) :
    inverse9 f t = xb (f t) (sh (inverse9 f) 9 t) := by
  rw [inverse9]
  by_cases h : 9 ≤ t <;> simp [sh,h]

theorem inverse9_correct (f : Stream) (t : Nat) : inc (inverse9 f) t = f t := by
  change xb (inverse9 f t) (sh (inverse9 f) 9 t) = f t
  rw [inverse9_unfold]
  exact xb_cancel_r _ _

theorem originalCircuit (x : Inputs) (w : Fin 94) (t : Nat) :
    encode x (w.val+12) t =
      rawGate (encode x) (fun u => inverse9 (encode x u)) (original (w.val+12)) t :=
  originalCodeCorrect x _ (fun u t => inverse9_correct (encode x u) t) w t


def originalCheck (w : Fin 94) : Bool :=
  let v := w.val+12
  let sender := ((sites[v]?).getD []).headD 999
  (original v).all (fun p =>
    decide (p.source < 106 ∧ 0 < p.delay) &&
    ((sites[p.source]?).getD []).contains sender &&
    (p.exponent == -1 || p.exponent == 0 || p.exponent == 1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem originalLocalPast : ∀ w : Fin 94, originalCheck w = true := by decide


end SixCode
#print axioms SixCode.originalCircuit
#print axioms SixCode.originalLocalPast

