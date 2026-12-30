import FixedCode
import HybridSignal

/-!
A physical slot reads its unique reservation, or sends a fixed zero
when idle. All choices of direction and of batch are independent of the
input. The only payload operations are forwarding and local binary XOR.
-/

namespace ThreeFans.Plan

variable {P : Plan}

theorem local_receive (r : P.Ready) (x y : Word) {i : Nat} (hi : i < P.net.inputs)
    (hl : P.Local x y (P.net.demand i).dst) (hp : P.Prior x y (P.net.demand i).dst 5) :
    ∀ a < P.delivered i, x i a = y i a := by
  intro a ha
  rcases coverage r i a ha with ⟨j, b, hj, hb, rfl, rfl⟩ | ⟨j, b, hj, hb, rfl, rfl⟩
  · have last := last_vertex r hj
    cases ht : (P.row j).tail.length with
    | zero =>
      rw [ht] at last
      exact hl _ hi last _ (P.raw_bound hj hb)
    | succ k =>
      rw [ht] at last
      have use : P.active (.hop j k b) := ⟨hj, by omega, hb⟩
      exact hp (.hop j k b) use last (Nat.lt_succ_of_le (stage_ok r use).2)
  · have loc := (locations r hj).2.2
    have e := ends P.circuit r.code j hj
    simp only [terminals, decide_eq_true_eq] at e
    have h := gate_local r (i := P.circuit.outputs+j) hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.add_lt_add_left hj _) x y (loc ▸ hl) (by rw [e.2.2.2.2.1, ← loc]; exact hp)
    rw [output_value _ r.code _ j hj, output_value _ r.code _ j hj] at h
    exact h

variable (P)

def blockSize (n i : Nat) := n * P.delivered i
def duration (n : Nat) := (n + 3) * P.rounds
def slice (x : Word) (b : Nat) : Word := fun i a => x i (b * P.delivered i + a)

def booked (n : Nat) (e : Edge) (t j : Nat) (z : Nat × Use) : Prop :=
  z.1 < n ∧ P.On e z.2 ∧ P.roundAt e z.1 z.2 = t ∧ P.slotAt e z.2 = j

open Classical in
noncomputable def reservation (n : Nat) (e : Edge) (t j : Nat) : Option (Nat × Use) :=
  if h : ∃ z, P.booked n e t j z then some h.choose else none

noncomputable def sourceAt (n : Nat) (e : Edge) (t j : Nat) : Nat :=
  match P.reservation n e t j with
  | none => e.u
  | some z => P.sender z.2

noncomputable def sinkAt (n : Nat) (e : Edge) (t j : Nat) : Nat :=
  match P.reservation n e t j with
  | none => e.v
  | some z => P.receiver z.2

noncomputable def transmit (n : Nat) (x : Word) (e : Edge) (t j : Nat) : Bool :=
  match P.reservation n e t j with
  | none => false
  | some z => P.signal (P.slice x z.1) z.2

variable {P} {n b t j : Nat} {e : Edge} {u : Use}

theorem reservation_ok {z : Nat × Use} (h : P.reservation n e t j = some z) :
    P.booked n e t j z := by
  unfold reservation at h
  split at h
  · next h' =>
    cases Option.some.inj h
    exact h'.choose_spec
  · contradiction

theorem reserved (r : P.Ready) (hb : b < n) (h : P.On e u) :
    P.reservation n e (P.roundAt e b u) (P.slotAt e u) = some (b,u) := by
  have ex : ∃ z, P.booked n e (P.roundAt e b u) (P.slotAt e u) z :=
    ⟨(b,u), hb, h, rfl, rfl⟩
  unfold reservation
  rw [dite_eq_left ex]
  obtain ⟨_, hu, ht, hs⟩ := ex.choose_spec
  obtain ⟨a, c⟩ := no_conflict r hu h ht hs
  exact congrArg some (Prod.ext a c)

theorem incident (P : Plan) (n : Nat) (e : Edge) (t j : Nat) :
    port (P.sourceAt n e t j) (P.sinkAt n e t j) = edgeKey e := by
  unfold sourceAt sinkAt
  cases h : P.reservation n e t j with
  | none => rfl
  | some z => exact (reservation_ok h).2.1.2.2

theorem local_slice (x y : Word) (hb : b < n) {v : Nat}
    (h : Own P.net (P.blockSize n) x y v) : P.Local (P.slice x b) (P.slice y b) v := by
  intro i hi he a ha
  exact h i hi he _ (Nat.lt_of_lt_of_eq (Blocks.earlier (s := 0) hb ha) (Nat.add_zero _))

theorem earlier_slice (r : P.Ready) (x y : Word) (hb : b < n) {v s : Nat}
    (h : Seen P.net (P.sinkAt n) (P.transmit n) x y v t)
    (before : ∀ e u, P.On e u → P.stage u < s → P.roundAt e b u < t) :
    P.Prior (P.slice x b) (P.slice y b) v s := by
  intro u hu hv hs
  obtain ⟨f, hf⟩ := on_edge r hu
  have res := reserved r hb hf
  have site : P.sinkAt n f (P.roundAt f b u) (P.slotAt f u) = v := by
    rw [sinkAt, res]
    exact hv
  have eq := h f hf.1 _ (before f u hf hs) _ (offset_ok r hf).2 site
  rw [transmit, transmit, res] at eq
  exact eq

theorem send_local (r : P.Ready) (x y : Word)
    (src : Own P.net (P.blockSize n) x y (P.sourceAt n e t j))
    (seen : Seen P.net (P.sinkAt n) (P.transmit n) x y (P.sourceAt n e t j) t) :
    P.transmit n x e t j = P.transmit n y e t j := by
  unfold transmit
  cases h : P.reservation n e t j with
  | none => rfl
  | some z =>
    obtain ⟨hb, on, rfl, _⟩ := reservation_ok h
    rw [sourceAt, h] at src seen
    apply local_send r _ _ on.2.1 (local_slice x y hb src)
    apply earlier_slice r _ _ hb seen
    intro f w hw hs
    apply precedence r hw
    have h₁ := stage_ok r hw.2.1
    have h₂ := stage_ok r on.2.1
    unfold frame
    omega

theorem receive_all (r : P.Ready) (x y : Word) {i : Nat} (hi : i < P.net.inputs)
    (src : Own P.net (P.blockSize n) x y (P.net.demand i).dst)
    (seen : Seen P.net (P.sinkAt n) (P.transmit n) x y (P.net.demand i).dst (P.duration n)) :
    ∀ a < P.blockSize n i, x i a = y i a := by
  intro a ha
  have hd : 0 < P.delivered i := Nat.pos_of_ne_zero (by
    intro h
    simp [blockSize, h] at ha)
  have hb : a / P.delivered i < n := (Nat.div_lt_iff_lt_mul hd).mpr ha
  have hp := earlier_slice r x y hb (s := 5) seen (fun _ _ h _ => (round_bound r hb h).1)
  have eq := local_receive r _ _ hi (local_slice x y hb src) hp _ (Nat.mod_lt a hd)
  unfold slice at eq
  rw [Nat.mul_comm, Nat.div_add_mod] at eq
  exact eq

noncomputable def protocol (r : P.Ready) (n : Nat) :
    FixedCode Bool P.net (P.blockSize n) (P.duration n) where
  sender := P.sourceAt n
  receiver := P.sinkAt n
  send := P.transmit n
  incident := fun e _ t _ j _ => incident P n e t j
  causal := fun _ _ _ _ _ _ x y => send_local r x y
  decode := fun _ hi x y => receive_all r x y hi

end ThreeFans.Plan
