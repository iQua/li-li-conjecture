import Hybrid

/-! Slot assignment and causality for any number of overlapping batches.
The start of a frame is indexed from zero. A use in stage one of batch
zero takes place in the first frame. -/

namespace ThreeFans.Plan
open Blocks

variable {P : Plan}

theorem reserve_lt {u : Use} {k : Port} (hu : P.active u) (hk : P.key u = k) :
    P.reserve k u < P.load k := by
  cases u with
  | hop i j a =>
    exact Nat.lt_of_lt_of_le (bound (P.hop_space hu hk).2) (Nat.le_add_right _ _)
  | send j a =>
    have b := bound (P.gate_space hu hk)
    rw [byGate, count_width] at b
    exact Nat.add_lt_add_left b _

theorem reserve_unique {u v : Use} {k : Port} (hu : P.active u) (hv : P.active v)
    (hk : P.key u = k) (hl : P.key v = k) (h : P.reserve k u = P.reserve k v) : u = v := by
  cases u <;> cases v
  · obtain ⟨a,b⟩ := P.hop_space hu hk
    obtain ⟨c,d⟩ := P.hop_space hv hl
    obtain ⟨rfl, e⟩ := unique b d h
    obtain ⟨rfl, rfl⟩ := unique a c e
    rfl
  · have t := bound (P.hop_space hu hk).2
    simp only [reserve] at h
    omega
  · have t := bound (P.hop_space hv hl).2
    simp only [reserve] at h
    omega
  · obtain ⟨rfl, rfl⟩ := unique (P.gate_space hu hk) (P.gate_space hv hl)
      (Nat.add_left_cancel h)
    rfl

theorem row_ok (r : P.Ready) {i : Nat} (hi : i < P.routes.length) :
    (P.row i).k < P.net.inputs ∧
    Network.lastSite (P.net.demand (P.row i).k).src (P.row i).tail =
      (P.net.demand (P.row i).k).dst ∧
    (∀ k ∈ (P.row i).trace P.net, k ∈ P.net.keyList) ∧
    (P.row i).tail.length ≤ 4 := by
  have h := r.walks (P.row i) (member P.routes hi _)
  simp only [Shipment.valid, Network.legal, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem physical_use (r : P.Ready) {u : Use} (hu : P.active u) :
    P.key u ∈ P.net.keyList := by
  cases u with
  | hop i j a =>
    obtain ⟨hi, hj, _⟩ := hu
    have n : j < ((P.row i).trace P.net).length := by
      rw [Shipment.trace, hop_length]; exact hj
    have m := (row_ok r hi).2.2.1 _ (member _ n (0,0))
    rw [Shipment.trace, hop_port _ _ _ hj] at m
    exact m
  | send j a =>
    have n : j < P.wires.length := by simpa [wires] using hu.1
    have m := of_decide_eq_true (List.all_eq_true.mp r.subgraph _ (member _ n (0,0)))
    rw [wire_at P hu.1] at m
    exact m

theorem stage_ok (r : P.Ready) {u : Use} (hu : P.active u) :
    1 ≤ P.stage u ∧ P.stage u ≤ 4 := by
  cases u with
  | hop i j a =>
    have h := (row_ok r hu.1).2.2.2
    exact ⟨Nat.succ_pos _, Nat.le_trans hu.2.1 h⟩
  | send j a =>
    have h := within_rounds P.circuit r.code 1 0 (P.circuit.inputs+j) (by decide)
      (Nat.le_add_right _ _) (Nat.add_lt_add_left hu.1 _)
    rw [timeAt, Nat.zero_add] at h
    exact h

def frame (P : Plan) (b : Nat) (u : Use) := b + (P.stage u - 1)

def roundAt (P : Plan) (e : Edge) (b : Nat) (u : Use) :=
  P.frame b u * P.rounds + P.reserve (edgeKey e) u / e.cap

def slotAt (P : Plan) (e : Edge) (u : Use) :=
  P.reserve (edgeKey e) u % e.cap

def On (P : Plan) (e : Edge) (u : Use) : Prop :=
  e ∈ P.net.links ∧ P.active u ∧ P.key u = edgeKey e

theorem on_edge (r : P.Ready) {u : Use} (hu : P.active u) :
    ∃ e, P.On e u := by
  obtain ⟨e, he, h⟩ := List.mem_map.mp (physical_use r hu)
  exact ⟨e, he, hu, h.symm⟩

theorem offset_ok (r : P.Ready) {u : Use} {e : Edge} (h : P.On e u) :
    P.reserve (edgeKey e) u / e.cap < P.rounds ∧ P.slotAt e u < e.cap := by
  have a := Nat.lt_of_lt_of_le (reserve_lt h.2.1 h.2.2) (r.budget e h.1)
  have pos : 0 < e.cap := Nat.pos_of_ne_zero (by intro z; simp [z] at a)
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr a, Nat.mod_lt _ pos⟩

theorem round_bound (r : P.Ready) {n b : Nat} {e : Edge} {u : Use}
    (hb : b < n) (h : P.On e u) :
    P.roundAt e b u < (n+3) * P.rounds ∧ P.slotAt e u < e.cap := by
  obtain ⟨ho, hs⟩ := offset_ok r h
  have hb' : P.frame b u < n+3 := by
    have := stage_ok r h.2.1
    unfold frame
    omega
  exact ⟨Nat.lt_of_lt_of_eq (earlier (s := 0) hb' ho) (Nat.add_zero _), hs⟩

theorem precedence (r : P.Ready) {e f : Edge} {u v : Use} {b c : Nat}
    (hu : P.On e u) (h : P.frame b u < P.frame c v) :
    P.roundAt e b u < P.roundAt f c v :=
  earlier h (offset_ok r hu).1

/-- Even uses in opposite directions have distinct (round, slot) pairs. -/
theorem no_conflict (r : P.Ready) {e : Edge} {u v : Use} {b c : Nat}
    (hu : P.On e u) (hv : P.On e v)
    (ht : P.roundAt e b u = P.roundAt e c v)
    (hs : P.slotAt e u = P.slotAt e v) : b = c ∧ u = v := by
  have hf : P.frame b u = P.frame c v := by
    rcases Nat.lt_trichotomy (P.frame b u) (P.frame c v) with h | h | h
    · exact False.elim (Nat.ne_of_lt (precedence (f := e) r hu h) ht)
    · exact h
    · exact False.elim (Nat.ne_of_lt (precedence (f := e) r hv h) ht.symm)
  rw [roundAt, roundAt, hf] at ht
  have eq := Blocks.split (Nat.add_left_cancel ht) hs
  have huv := reserve_unique hu.2.1 hv.2.1 hu.2.2 hv.2.2 eq
  subst v
  exact ⟨Nat.add_right_cancel hf, rfl⟩

end ThreeFans.Plan
