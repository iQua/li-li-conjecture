import Generalizations.Algebra.IntegralWord
import Generalizations.Code.IntegralCausalCode
import WireNetwork

/-!
# Integer-coefficient state evolution on the original circuit incidence

No permutation or decoding identity is assumed by the circuit definition.
Those properties must be established for the word produced by the compiler.
-/

namespace LiLi.Generalizations.Code.IntegralCircuit

open LiLi.WireNetwork

variable {N M : ℕ} (C : Circuit N M) (coefficient : Fin M → ℤ)
variable {A : Type*} [AddCommGroup A]

def step (q : Fin M) (x : Fin N → A) : Fin N → A :=
  Function.update x (C.target q) (x (C.target q) + coefficient q • x (C.control q))

def state (x : Fin N → A) : ℕ → (Fin N → A)
  | 0 => x
  | n + 1 => if h : n < M then step C coefficient ⟨n, h⟩ (state x n) else state x n

@[simp] theorem state_zero (x : Fin N → A) : state C coefficient x 0 = x := rfl

theorem state_gate (x : Fin N → A) (q : Fin M) :
    state C coefficient x (q.val + 1) = step C coefficient q (state C coefficient x q.val) := by
  simp [state, q.isLt]

theorem state_unchanged (x : Fin N → A) (a b : ℕ) (r : Fin N)
    (hab : a ≤ b)
    (hn : ∀ q : Fin M, a ≤ q.val → q.val < b → C.target q ≠ r) :
    state C coefficient x a r = state C coefficient x b r := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n han ih =>
    have hp : ∀ q : Fin M, a ≤ q.val → q.val < n → C.target q ≠ r := by
      intro q hqa hqn
      exact hn q hqa (by omega)
    rw [ih hp]
    simp only [state]
    split_ifs with h
    · simp only [step]
      rw [Function.update_of_ne (Ne.symm (hn ⟨n, h⟩ han (Nat.lt_succ_self n)))]
    · rfl

noncomputable def wireValue (x : Fin N → A) (e : C.Edge) : A :=
  state C coefficient x (C.startStep e) e.1

theorem wireValue_at_recipient (x : Fin N → A) (e : C.Edge) :
    wireValue C coefficient x e = state C coefficient x (C.endStep e) e.1 := by
  apply state_unchanged C coefficient x _ _ _ (C.startStep_le_endStep e)
  intro q ha hb ht
  apply C.no_use_inside_segment e q ha hb
  simp [Circuit.uses, ht]

@[simp] theorem value_incoming (x : Fin N → A) (q : Fin M) (r : Fin N)
    (h : q ∈ C.uses r) :
    wireValue C coefficient x (C.incoming q r h) = state C coefficient x q.val r := by
  rw [wireValue_at_recipient]
  change state C coefficient x (if hi : (C.position r q h).val < (C.uses r).card then
    (C.occurrence r ⟨(C.position r q h).val, hi⟩).val else M) r = _
  rw [dif_pos (C.position r q h).isLt]
  change state C coefficient x (C.occurrence r (C.position r q h)).val r = _
  rw [C.occurrence_position]

@[simp] theorem value_outgoing (x : Fin N → A) (q : Fin M) (r : Fin N)
    (h : q ∈ C.uses r) :
    wireValue C coefficient x (C.outgoing q r h) =
      state C coefficient x (q.val + 1) r := by
  simp only [wireValue, Circuit.startStep, Circuit.outgoing, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  change state C coefficient x ((C.occurrence r (C.position r q h)).val + 1) r = _
  rw [C.occurrence_position]

theorem local_equations (x : Fin N → A) (q : Fin M) :
    wireValue C coefficient x (C.outgoing q (C.control q) (C.control_mem_uses q)) =
      wireValue C coefficient x (C.incoming q (C.control q) (C.control_mem_uses q)) ∧
    wireValue C coefficient x (C.outgoing q (C.target q) (C.target_mem_uses q)) =
      wireValue C coefficient x (C.incoming q (C.target q) (C.target_mem_uses q)) +
        coefficient q • wireValue C coefficient x
          (C.incoming q (C.control q) (C.control_mem_uses q)) := by
  simp only [value_outgoing, value_incoming, state_gate, step]
  constructor
  · rw [Function.update_of_ne (C.distinct q)]
  · simp

theorem source_value (x : Fin N → A) (r : Fin N) :
    wireValue C coefficient x ⟨r, ⟨0, by omega⟩⟩ = x r := by
  simp [wireValue, Circuit.startStep]

theorem sink_value (x : Fin N → A) (r : Fin N) :
    wireValue C coefficient x ⟨r, ⟨(C.uses r).card, by omega⟩⟩ =
      state C coefficient x M r := by
  rw [wireValue_at_recipient]
  simp [Circuit.endStep]

/-- Actual integral payload rows for every register strand. -/
noncomputable def wireRow (e : C.Edge) : IntegralForm.Row (Fin N) :=
  wireValue C coefficient IntegralForm.basis e

/-- Actual integral payload row crossing the split internal edge of a gate. -/
noncomputable def controlRow (q : Fin M) : IntegralForm.Row (Fin N) :=
  state C coefficient IntegralForm.basis q.val (C.control q)

@[simp] theorem incoming_control_row (q : Fin M) :
    wireRow C coefficient (C.incoming q (C.control q) (C.control_mem_uses q)) =
      controlRow C coefficient q := value_incoming C coefficient _ _ _ _

theorem outgoing_control_row (q : Fin M) :
    wireRow C coefficient (C.outgoing q (C.control q) (C.control_mem_uses q)) =
      controlRow C coefficient q := by
  exact (local_equations C coefficient IntegralForm.basis q).1.trans
    (incoming_control_row C coefficient q)

theorem outgoing_target_row (q : Fin M) :
    wireRow C coefficient (C.outgoing q (C.target q) (C.target_mem_uses q)) =
      wireRow C coefficient (C.incoming q (C.target q) (C.target_mem_uses q)) +
        coefficient q • controlRow C coefficient q := by
  exact (local_equations C coefficient IntegralForm.basis q).2.trans (by
    rw [show wireValue C coefficient IntegralForm.basis
      (C.incoming q (C.control q) (C.control_mem_uses q)) = controlRow C coefficient q from
        incoming_control_row C coefficient q]
    rfl)

#print axioms local_equations
#print axioms outgoing_target_row

end LiLi.Generalizations.Code.IntegralCircuit
