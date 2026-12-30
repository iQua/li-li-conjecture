import HybridProtocol

/-! Linearity is a property of the actual symbol emitted in each slot,
including the idle slots. No certificate mask is used by a sender. -/

namespace ThreeFans

def plusBits (x y : Words Bool) : Words Bool := fun i a => x i a ^^ y i a

def FixedCode.Linear {G : Network} {size : Nat → Nat} {t : Nat}
    (c : FixedCode Bool G size t) : Prop :=
  ∀ x y e r j, c.send (plusBits x y) e r j = (c.send x e r j ^^ c.send y e r j)

def Binary (G : Network) (size : Nat → Nat) (t : Nat) : Prop :=
  ∃ c : FixedCode Bool G size t, c.Linear

/-- For every rational threshold below a/b, some finite number of
launches beats that threshold despite the three final frames. -/
theorem amortize {p q a b : Nat} (h : p * b < q * a) :
    ∃ n : Nat, 0 < n ∧ p * ((n+3) * b) < q * (n * a) := by
  let n := 3 * (p*b) + 1
  refine ⟨n, Nat.succ_pos _, ?_⟩
  have step := Nat.mul_le_mul_left n h
  rw [Nat.mul_succ] at step
  rw [Nat.mul_left_comm p, Nat.mul_left_comm q, Nat.add_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self _) _) step

namespace Plan

theorem linear_mask (x y : Nat → Bool) (m n : Nat) :
    evalMask m (fun i => x i ^^ y i) n = (evalMask m x n ^^ evalMask m y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evalMask, ih]
    generalize m.testBit n = a
    generalize x n = b
    generalize y n = c
    generalize evalMask m x n = d
    generalize evalMask m y n = e
    revert a b c d e
    decide

theorem linear_value (G : Network) (hc : CodeChecks G) (x y : Nat → Bool) (i : Nat)
    (hi : i < G.size) :
    value G (fun j => x j ^^ y j) i = (value G x i ^^ value G y i) := by
  unfold value
  rw [run_exact G G.program _ (checked G hc) _ _ hi (Nat.le_refl _),
    run_exact G G.program x (checked G hc) _ _ hi (Nat.le_refl _),
    run_exact G G.program y (checked G hc) _ _ hi (Nat.le_refl _)]
  exact linear_mask _ _ _ _

variable {P : Plan}

theorem linear_signal (r : P.Ready) (x y : Word) {u : Use} (hu : P.active u) :
    P.signal (plusBits x y) u = (P.signal x u ^^ P.signal y u) := by
  cases u with
  | hop => rfl
  | send j a =>
    have h : P.circuit.inputs + j < P.circuit.outputs := Nat.add_lt_add_left hu.1 _
    exact linear_value P.circuit r.code (P.feed x a) (P.feed y a) _
      (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

theorem linear (r : P.Ready) (n : Nat) : (protocol r n).Linear := by
  intro x y e t j
  change P.transmit n (plusBits x y) e t j = (P.transmit n x e t j ^^ P.transmit n y e t j)
  unfold transmit
  cases h : P.reservation n e t j with
  | none => rfl
  | some z =>
    exact linear_signal r (P.slice x z.1) (P.slice y z.1) (reservation_ok h).2.1.2.1

theorem realizes (r : P.Ready) (n : Nat) (sizes : Nat → Nat) (t : Nat)
    (h : ∀ i < P.net.inputs, P.blockSize n i = sizes i)
    (ht : P.duration n = t) : Binary P.net sizes t := by
  subst t
  let c := protocol r n
  have own {x y : Word} {v : Nat} (a : Own P.net sizes x y v) :
      Own P.net (P.blockSize n) x y v := by
    intro i hi he
    rw [h i hi]
    exact a i hi he
  refine ⟨{ sender := c.sender, receiver := c.receiver, send := c.send,
            incident := c.incident, causal := ?_, decode := ?_ }, linear r n⟩
  · intro e he u hu j hj x y hx hy
    exact c.causal e he u hu j hj x y (own hx) hy
  · intro i hi x y hx hy
    rw [← h i hi]
    exact c.decode i hi x y (own hx) hy

#print axioms realizes

end Plan
end ThreeFans
