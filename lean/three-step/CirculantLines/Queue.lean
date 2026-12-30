import CirculantLines.Code

/-! A concrete state with one short entry and two nonempty long queues.
Here m = s+2. The state has 1 + (s+3) + (s+1) = 2m+1 entries. -/
namespace CirculantLines

abbrev Queue (R : Type*) (s : ℕ) := Fin (s+1) → R
abbrev Gate (R : Type*) := R → R → R → R × R × R

@[ext] structure State (R : Type*) (s : ℕ) where
  a : R
  b : Queue R (s+2)
  c : Queue R s

variable {R : Type*} {s : ℕ}

def pushQ (q : Queue R s) (x : R) : Queue R s :=
  fun i => if h : i.val < s then q ⟨i.val+1,by omega⟩ else x

/-- Iterating the update is independent of any periodicity hypothesis. -/
def run (gate : Gate R) (start : State R s) : ℕ → State R s
  | 0 => start
  | i+1 =>
    let q := run gate start i
    let out := gate q.a (q.b 0) (q.c 0)
    ⟨out.1, pushQ q.b out.2.1, pushQ q.c out.2.2⟩

def output (gate : Gate R) (start : State R s) (i : ℕ) :=
  let q := run gate start i
  gate q.a (q.b 0) (q.c 0)

theorem future_head (f : ℕ → Queue R s) (v : ℕ → R)
    (step : ∀ j, f (j+1) = pushQ (f j) (v j)) (j i : ℕ) (hi : i ≤ s) :
    f (j+i) 0 = f j ⟨i,by omega⟩ := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [show j+(i+1)=j+1+i by omega,ih (j+1) (by omega),step]
    exact dite_eq_left (show i < s by omega)

theorem new_head (f : ℕ → Queue R s) (v : ℕ → R)
    (step : ∀ j, f (j+1) = pushQ (f j) (v j)) (j : ℕ) :
    f (j+(s+1)) 0 = v j := by
  rw [show j+(s+1)=j+1+s by omega,future_head f v step (j+1) s le_rfl,step]
  exact dite_eq_right (show ¬s < s by omega)

theorem queue_return (f : ℕ → Queue R s) (v : ℕ → R)
    (step : ∀ j, f (j+1) = pushQ (f j) (v j)) {n : ℕ}
    (repeatHead : ∀ i, f (i+n) 0 = f i 0) :
    f n = f 0 := by
  funext i
  have hi : i.val ≤ s := by omega
  have h := repeatHead i.val
  rw [Nat.add_comm, future_head f v step n i.val hi] at h
  have h0 := future_head f v step 0 i.val hi
  rw [Nat.zero_add] at h0
  exact h.trans h0

theorem b_head (g : Gate R) (q : State R s) (i : ℕ) :
    (run g q (i+(s+3))).b 0 = (output g q i).2.1 :=
  new_head (fun j => (run g q j).b) (fun j => (output g q j).2.1)
    (fun _ => rfl) i

theorem c_head (g : Gate R) (q : State R s) (i : ℕ) :
    (run g q (i+(s+1))).c 0 = (output g q i).2.2 :=
  new_head (fun j => (run g q j).c) (fun j => (output g q j).2.2)
    (fun _ => rfl) i

theorem of_heads (g : Gate R) (q : State R s) (n : ℕ)
    (h : (∀ i, (run g q (i+n)).a = (run g q i).a) ∧
         (∀ i, (run g q (i+n)).b 0 = (run g q i).b 0) ∧
         (∀ i, (run g q (i+n)).c 0 = (run g q i).c 0)) :
    run g q n = q := by
  apply State.ext
  · simpa only [Nat.zero_add,run] using h.1 0
  · exact queue_return (fun j => (run g q j).b) (fun j => (output g q j).2.1)
      (fun _ => rfl) h.2.1
  · exact queue_return (fun j => (run g q j).c) (fun j => (output g q j).2.2)
      (fun _ => rfl) h.2.2

def mix [CommRing R] (t u : R) : Gate R :=
  fun a b c => (a+b+c, a+b+t*c, -a-u*b)

theorem gate_identity [CommRing R] (t u : R) (ht : t*u=1) (hs : t+u=1) (q : State R s) :
    run (mix t u) q (3*(s+2)) = q := by
  let g := mix t u
  apply of_heads
  exact streams (s+1) t u ht hs (fun j => (run g q j).a)
    (fun j => (run g q j).b 0) (fun j => (run g q j).c 0)
    (fun _ => rfl) (b_head g q) (c_head g q)

def fixedGate : Gate (ZMod 3) := fun a b c => (c+a-b, c-a+b, -a-b)

/-- Identity on *every* initial ternary queue state, with no assumption on the input. -/
theorem fixed_gate_identity (q : State (ZMod 3) s) :
    run fixedGate q (3*(s+2)) = q := by
  apply of_heads
  exact ternary (s+1) (fun j => (run fixedGate q j).a)
    (fun j => (run fixedGate q j).b 0) (fun j => (run fixedGate q j).c 0)
    (fun _ => rfl) (b_head fixedGate q) (c_head fixedGate q)

end CirculantLines
