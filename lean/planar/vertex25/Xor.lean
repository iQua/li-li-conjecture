import Base

namespace ThreeFans

structure CodeChecks (G : Network) : Prop where
  demands : G.demands.size = G.inputs
  length : G.program.size = G.size
  physical_length : (edgeSlots G.links).length = G.slots
  slots : (physical G G.program).map wireKey = edgeSlots G.links
  gates : (List.range G.size).all (checkGate G G.program) = true
  ends : (List.range G.inputs).all (terminals G G.program G.demands) = true

variable (G : Network) (hC : CodeChecks G)

include hC in
theorem checked : ∀ i < G.size, checkGate G G.program i = true := by
  intro i hi
  exact List.all_eq_true.mp hC.gates i (List.mem_range.mpr hi)

include hC in
theorem ends : ∀ i < G.inputs, terminals G G.program G.demands i = true := by
  intro i hi
  exact List.all_eq_true.mp hC.ends i (List.mem_range.mpr hi)

include hC in
theorem recovery (x : Nat → Bool) (i : Nat) (hi : i < G.inputs) :
    run G G.program x 5 (G.outputs+i) = x i :=
  decode G G.program G.demands (checked G hC) (ends G hC) x i hi

/-- A stage-zero input is present locally at the start of its batch.
Stage five is the free local decoding after all four sending stages. -/
def timeAt (b i : Nat) := b + (atLabel G.program i).stage

include hC in
theorem local_and_earlier (b i j : Nat)
    (hi : G.inputs ≤ i) (hu : i < G.size) (hj : j ∈ (atLabel G.program i).args) :
    j < G.outputs ∧ (atLabel G.program j).dst = (atLabel G.program i).src ∧
    timeAt G b j < timeAt G b i := by
  have g := checked G hC i hu
  have hni := Nat.not_lt.mpr hi
  simp only [checkGate, hni, ite_false, Bool.and_eq_true] at g
  have req := List.all_eq_true.mp g.1.2 j hj
  simp only [decide_eq_true_eq] at req
  exact ⟨req.1, req.2.1, Nat.add_lt_add_left req.2.2 b⟩

include hC in
theorem within_rounds (n b i : Nat) (hb : b < n) (hl : G.inputs ≤ i) (hh : i < G.outputs) :
    1 ≤ timeAt G b i ∧ timeAt G b i ≤ n + 3 := by
  have g := checked G hC i (Nat.lt_of_lt_of_le hh (Nat.le_add_right _ _))
  have hni := Nat.not_lt.mpr hl
  simp only [checkGate, hni, ite_false, Bool.and_eq_true, decide_eq_true_eq] at g
  have bound := g.1.1.2.2 hh
  unfold timeAt
  omega

/-- The label of a physical transmission is its fixed slot. -/
theorem slot_injective (b c i : Nat) (h : timeAt G b i = timeAt G c i) : b = c :=
  Nat.add_right_cancel h

/-- A bit executed once at its own stage. Input bits are available locally. -/
def value (x : Nat → Bool) (i : Nat) := run G G.program x (atLabel G.program i).stage i

theorem input_value (x : Nat → Bool) (i : Nat) (hi : i < G.inputs) :
    value G x i = x i := by
  unfold value
  cases (atLabel G.program i).stage <;> simp [run, hi]

include hC in
/-- Operational semantics: the bit is obtained by reading precisely the
stored outputs of earlier local events, each of them executed once. -/
theorem value_eq (x : Nat → Bool) (i : Nat) (hi : G.inputs ≤ i) (hu : i < G.size) :
    value G x i = sumBits (value G x) (atLabel G.program i).args := by
  have h := checked G hC i hu
  simp only [checkGate, Nat.not_lt.mpr hi, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold value
  rw [run_exact G G.program x (checked G hC) _ _ hu (Nat.le_refl _), ← h.2]
  symm
  apply evalArgs
  intro j hj
  have hl := (local_and_earlier G hC 0 i j hi hu hj).1
  exact run_exact G G.program x (checked G hC) _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _))
    (Nat.le_refl _)

include hC in
theorem output_value (x : Nat → Bool) (i : Nat) (hi : i < G.inputs) :
    value G x (G.outputs+i) = x i := by
  have he := ends G hC i hi
  simp only [terminals, decide_eq_true_eq] at he
  unfold value
  rw [he.2.2.2.2.1]
  exact recovery G hC x i hi

end ThreeFans

