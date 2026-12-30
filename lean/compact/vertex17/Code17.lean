import Gates17

namespace Seventeen

abbrev Messages (A : Type) (n : Nat) := Session → Fin n → A
abbrev Directions (t : Nat) := Lane → Fin t → Bool
abbrev Transcript (A : Type) (n t : Nat) := Messages A n → Lane → Fin t → A

variable {A : Type} {n t : Nat}

def sender (d : Directions t) (w : Lane) (j : Fin t) :=
  if d w j then head w else tail w

def receiver (d : Directions t) (w : Lane) (j : Fin t) :=
  if d w j then tail w else head w

/-- Two inputs give the same local observations before a specified round. -/
def Agree (d : Directions t) (s : Transcript A n t)
    (x y : Messages A n) (v : Site) (before : Nat) : Prop :=
  (∀ k, (demand k).1 = v → x k = y k) ∧
  (∀ w j, receiver d w j = v → j.val < before → s x w j = s y w j)

/-- A fixed schedule assigns each capacity lane one direction per round.
The transcript must factor through the sender's observations, and the
receiver's final observations must determine its requested message. -/
structure Code (A : Type) (n t : Nat) where
  directions : Directions t
  send : Transcript A n t
  causal : ∀ x y w j, Agree directions send x y (sender directions w j) j.val →
    send x w j = send y w j
  decode : ∀ x y k, Agree directions send x y (demand k).2 t → x k = y k

namespace Pipeline

open Gates

def duration (B : Nat) := 3 * (B + 9)
def forward (t : Nat) : Directions t := fun _ _ => false

variable {B : Nat}

def index (b : Fin B) (i : Bit) : Fin (3 * B) := ⟨3 * b.val + i.val, by omega⟩

theorem all_indices (z : Fin (3 * B)) : ∃ b : Fin B, ∃ i : Bit, index b i = z := by
  refine ⟨⟨z.val / 3, by omega⟩, ⟨z.val % 3, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [index]
  omega

def batch (x : Messages Bool (3 * B)) (b : Fin B) : Batch :=
  fun k i => x k (index b i)

def launch (b : Fin B) (w : Lane) (i : Bit) : Fin (duration B) :=
  ⟨3 * (b.val + tick (tail w)) + i.val, by
    have h := (timing w).2
    unfold duration
    omega⟩

theorem earlier (b : Fin B) (u w : Lane) (h : head u = tail w) (i j : Bit) :
    (launch b u i).val < (launch b w j).val := by
  have step := (timing u).1
  rw [h] at step
  simp only [launch]
  omega

def active (w : Lane) (j : Fin (duration B)) : Option (Fin B × Bit) :=
  if h : tick (tail w) ≤ j.val / 3 ∧ j.val / 3 - tick (tail w) < B then
    some (⟨j.val / 3 - tick (tail w), h.2⟩, ⟨j.val % 3, by omega⟩)
  else none

theorem scheduled (b : Fin B) (w : Lane) (i : Bit) :
    active w (launch b w i) = some (b, i) := by
  unfold active
  split
  · apply congrArg some
    apply Prod.ext <;> apply Fin.ext <;> simp only [launch] <;> omega
  · rename_i h
    simp only [launch] at h
    omega

theorem scheduled_back (b : Fin B) (w : Lane) (i : Bit) (j : Fin (duration B))
    (h : active w j = some (b, i)) : launch b w i = j := by
  unfold active at h
  split at h
  · have hp := Option.some.inj h
    have hb := congrArg (fun p => p.1.val) hp
    have hi := congrArg (fun p => p.2.val) hp
    apply Fin.ext
    simp only [launch] at *
    omega
  · contradiction

theorem exclusive (w : Lane) (a b : Fin B) (i j : Bit)
    (h : launch a w i = launch b w j) : a = b ∧ i = j := by
  have h' := congrArg (active w) h
  rw [scheduled, scheduled] at h'
  exact Prod.mk.inj (Option.some.inj h')

def signal : Transcript Bool (3 * B) (duration B) :=
  fun x w j =>
    match active w j with
    | none => false
    | some (b,i) => value (batch x b) (transfer w i)

theorem sent (x : Messages Bool (3 * B)) (b : Fin B) (w : Lane) (i : Bit) :
    signal x w (launch b w i) = value (batch x b) (transfer w i) := by
  unfold signal
  rw [scheduled]

def observation (x : Messages Bool (3 * B)) (b : Fin B) : Port → Bit → Bool
  | .src k, i => x k (index b i)
  | .wire w, i => signal x w (launch b w i)

theorem observations (x : Messages Bool (3 * B)) (b : Fin B) :
    observation x b = readPort (batch x b) := by
  funext a i
  cases a with
  | src k => rfl
  | wire w => exact sent x b w i

/-- The signal at every active slot is obtained from the local XOR row. -/
theorem encoder (x : Messages Bool (3 * B)) (b : Fin B) (w : Lane) (i : Bit) :
    signal x w (launch b w i) = combine (observation x b) (row w) i := by
  rw [observations, local_send, sent]

/-- Each requested bit is recovered from the actual incident lanes. -/
theorem recovered (x : Messages Bool (3 * B)) (b : Fin B) (k : Session) (i : Bit) :
    combine (observation x b) (decoder k) i = x k (index b i) := by
  rw [observations, local_decode]
  rfl

theorem reads_agree {x y : Messages Bool (3 * B)} (b : Fin B) {v : Site} {before : Nat}
    (h : Agree (forward (duration B)) signal x y v before)
    (early : ∀ u, head u = v → ∀ j, (launch b u j).val < before) :
    ∀ a i, available v a = true → observation x b a i = observation y b a i := by
  intro a i hv
  cases a with
  | src k =>
    have hk : (demand k).1 = v := eq_of_beq hv
    exact congrFun (h.1 k hk) (index b i)
  | wire w =>
    have hw : head w = v := eq_of_beq hv
    exact h.2 w (launch b w i) hw (early w hw i)

theorem causal (x y : Messages Bool (3 * B)) (w : Lane) (j : Fin (duration B))
    (h : Agree (forward (duration B)) signal x y (tail w) j.val) :
    signal x w j = signal y w j := by
  cases h' : active w j with
  | none => simp [signal, h']
  | some q =>
    obtain ⟨b, i⟩ := q
    have ht := scheduled_back b w i j h'
    subst j
    rw [encoder, encoder]
    exact congruent (send_rows w i).1 (reads_agree b h
      (fun u hu m => earlier b u w hu m i))

theorem decode (x y : Messages Bool (3 * B)) (k : Session)
    (h : Agree (forward (duration B)) signal x y (demand k).2 (duration B)) :
    x k = y k := by
  funext z
  obtain ⟨b,i,rfl⟩ := all_indices z
  rw [← recovered x b k i, ← recovered y b k i]
  exact congruent (output_rows k i).1 (reads_agree b h
    (fun u _ m => (launch b u m).isLt))

def code (B : Nat) : Code Bool (3 * B) (duration B) where
  directions := forward (duration B)
  send := signal
  causal := causal
  decode := decode

def finiteCode : Code Bool 663 690 := code 221

theorem approaching_one (p q : Nat) (h : p < q) :
    ∃ n t, 0 < t ∧ p*t < q*n ∧ Nonempty (Code Bool n t) := by
  let m := 9 * p + 1
  refine ⟨3*m, duration m, ?_, ?_, ⟨code m⟩⟩
  · unfold duration
    omega
  · calc
      p * duration m = p * (3*m) + p * 27 := by
        unfold duration
        rw [Nat.mul_add 3, Nat.mul_add p]
      _ < (p+1) * (3*m) := by
        rw [Nat.succ_mul p (3*m)]
        unfold m
        omega
      _ ≤ q * (3*m) := Nat.mul_le_mul_right _ h

end Pipeline
end Seventeen

#print axioms Seventeen.Pipeline.encoder
#print axioms Seventeen.Pipeline.recovered
#print axioms Seventeen.Pipeline.finiteCode
#print axioms Seventeen.Pipeline.approaching_one
