import CirculantLines.Protocol
import CirculantLines.Binary

namespace CirculantLines.Line

variable {s j : ℕ} {R : Type}

def entry (q : State R s) : (d : Port) → Fin (delay s d) → R
  | .short, _ => q.a
  | .high, i => q.b i
  | .low, i => q.c i

def head (q : State R s) : Port → R
  | .short => q.a
  | .high => q.b 0
  | .low => q.c 0

def select (v : R × R × R) : Port → R
  | .short => v.1
  | .high => v.2.1
  | .low => v.2.2

theorem run_add (g : Gate R) (q : State R s) (n i : ℕ) :
    run g q (n+i) = run g (run g q n) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change run g q ((n+i)+1) = run g (run g q n) (i+1)
    simp only [run, ih]

/-- The initial d arrivals are the messages sourced at their own sites. -/
theorem source (g : Gate R) (q : State R s) (d : Port) (h : j < delay s d) :
    head (run g q j) d = entry q d ⟨j,h⟩ := by
  cases d with
  | short =>
    change j < 1 at h
    have hj : j = 0 := by omega
    subst j
    rfl
  | high =>
    change j < s+3 at h
    have e := future_head (fun i => (run g q i).b) (fun i => (output g q i).2.1)
      (fun _ => rfl) 0 j (by omega)
    rw [Nat.zero_add] at e
    exact e
  | low =>
    change j < s+1 at h
    have e := future_head (fun i => (run g q i).c) (fun i => (output g q i).2.2)
      (fun _ => rfl) 0 j (by omega)
    rw [Nat.zero_add] at e
    exact e

theorem next (g : Gate R) (q : State R s) (d : Port) (j : ℕ) :
    head (run g q (j+delay s d)) d = select (output g q j) d := by
  cases d with
  | short => rfl
  | high => exact b_head g q j
  | low => exact c_head g q j

/-- Every later input is the output of the actual predecessor on its edge. -/
theorem wire (g : Gate R) (q : State R s) (d : Port) (h : delay s d ≤ j) :
    head (run g q j) d = select (output g q (j-delay s d)) d := by
  rw [← next,Nat.sub_add_cancel h]

/-- An identity on the state returns the original message to each prescribed
sink. The statement applies to both concrete gates in the paper. -/
theorem paired (g : Gate R) (q : State R s) (h : run g q (sites s) = q)
    (d : Port) (i : Fin (delay s d)) :
    select (output g q (sink s d i)) d = entry q d i := by
  rw [← next,(sink_bounds s d i).2.2,run_add,h]
  exact source g q d i.isLt

theorem ternary_paired (q : State (ZMod 3) s) (d : Port) (i : Fin (delay s d)) :
    select (output fixedGate q (sink s d i)) d = entry q d i :=
  paired _ _ (fixed_gate_identity q) d i

abbrev Bits (B : ℕ) := Fin B × Bool

open Binary

variable {B : ℕ}

/-- Each coordinate (b,l) of each message is a separate, arbitrary source bit. -/
def state (x : Input s (Bits B)) (b : Fin B) : State Binary.Symbol s :=
  ⟨⟨x .short ⟨0,by simp [delay]⟩ (b,false),x .short ⟨0,by simp [delay]⟩ (b,true)⟩,
   fun i => ⟨x .high i (b,false),x .high i (b,true)⟩,
   fun i => ⟨x .low i (b,false),x .low i (b,true)⟩⟩

theorem state_bit (x : Input s (Bits B)) (b : Fin B) (l : Bool)
    (d : Port) (i : Fin (delay s d)) :
    bit l (entry (state x b) d i) = x d i (b,l) := by
  cases d with
  | short =>
    have e : i = ⟨0,by simp [delay]⟩ := Fin.ext (by have := i.isLt; simp [delay] at *; omega)
    subst i
    cases l <;> rfl
  | high | low => cases l <;> rfl

def response (x : Input s (Bits B)) (b : Fin B) (j : ℕ) (l : Bool) (d : Port) : Bool :=
  bit l (select (output gate (state x b) j) d)

theorem response_at_sink (x : Input s (Bits B)) (b : Fin B) (l : Bool)
    (d : Port) (i : Fin (delay s d)) :
    response x b (sink s d i) l d = x d i (b,l) := by
  rw [response,paired gate _ (binary_identity _),state_bit]

end CirculantLines.Line
