import Generalizations.Code.IntegralCodeCircuit
import Generalizations.Code.IntegralCircuit
import PhaseMetric
import WireNetwork
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Fintype.EquivFin

/-!
# Enumerating a phased integer-transvection word as a concrete wire circuit

This file transports actual gate lists to the finite ordinal register model and
derives numeric layer phases from a list of local/cross blocks. No routing or
coding conclusion is assumed by the phase bookkeeping.
-/

namespace LiLi.Generalizations.Code.IntegralPhaseBridge

open LiLi.Generalizations.Code.IntegralCodeCircuit LiLi.WireNetwork

section Enumeration
variable {R : Type*} [Fintype R] [DecidableEq R]

noncomputable def circuitOfWord (gs : List (Gate R)) : Circuit (Fintype.card R) gs.length where
  control q := Fintype.equivFin R (gs.get q).control
  target q := Fintype.equivFin R (gs.get q).target
  distinct q := fun h => (gs.get q).distinct ((Fintype.equivFin R).injective h)

def coefficients (gs : List (Gate R)) (q : Fin gs.length) : ℤ := (gs.get q).coefficient

noncomputable def encodeState (x : R → Scalar) : Fin (Fintype.card R) → Scalar :=
  fun i => x ((Fintype.equivFin R).symm i)

@[simp] theorem encodeState_at (x : R → Scalar) (r : R) :
    encodeState x (Fintype.equivFin R r) = x r := by simp [encodeState]

theorem encoded_step (gs : List (Gate R)) (q : Fin gs.length) (x : R → Scalar) :
    IntegralCircuit.step (circuitOfWord gs) (coefficients gs) q (encodeState x) = encodeState ((gs.get q).apply x) := by
  funext i
  simp only [IntegralCircuit.step, circuitOfWord, coefficients, Gate.apply, encodeState, zsmul_eq_mul]
  by_cases h : i = Fintype.equivFin R (gs.get q).target
  · subst i
    simp
  · have hn : (Fintype.equivFin R).symm i ≠ (gs.get q).target := by
      intro he
      apply h
      simpa using congrArg (Fintype.equivFin R) he
    simp only [List.get_eq_getElem] at h hn ⊢
    rw [Function.update_of_ne h, Function.update_of_ne hn]
    rfl

theorem circuit_prefix_execution (gs : List (Gate R)) (n : ℕ) (hn : n ≤ gs.length)
    (x : R → Scalar) :
    IntegralCircuit.state (circuitOfWord gs) (coefficients gs) (encodeState x) n = encodeState (Gate.execute (gs.take n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < gs.length := by omega
      rw [IntegralCircuit.state_gate (circuitOfWord gs) (coefficients gs) (encodeState x) ⟨n,hlt⟩, ih (by omega)]
      rw [List.take_succ_eq_append_getElem hlt, Gate.execute_append]
      simpa only [Gate.execute_cons, Gate.execute_nil, List.get_eq_getElem] using
        encoded_step gs ⟨n,hlt⟩ (Gate.execute (gs.take n) x)

theorem circuit_execution (gs : List (Gate R)) (x : R → Scalar) :
    IntegralCircuit.state (circuitOfWord gs) (coefficients gs) (encodeState x) gs.length = encodeState (Gate.execute gs x) := by
  simpa using circuit_prefix_execution gs gs.length le_rfl x

noncomputable def encodedPerm (p : Equiv.Perm R) : Equiv.Perm (Fin (Fintype.card R)) :=
  (Fintype.equivFin R).symm.trans (p.trans (Fintype.equivFin R))

theorem circuit_permutation (gs : List (Gate R)) (p : Equiv.Perm R)
    (hp : ∀ x r, Gate.execute gs x (p r) = x r)
    (x : Fin (Fintype.card R) → Scalar) (i : Fin (Fintype.card R)) :
    IntegralCircuit.state (circuitOfWord gs) (coefficients gs) x gs.length (encodedPerm p i) = x i := by
  let y : R → Scalar := fun r => x (Fintype.equivFin R r)
  have hx : encodeState y = x := by funext j; simp [encodeState, y]
  rw [← hx, circuit_execution]
  simpa [encodedPerm, encodeState, y] using hp y ((Fintype.equivFin R).symm i)

end Enumeration

structure TaggedGate (R E : Type*) where
  gate : Gate R
  edge : Option E
  phase : ℕ

section Tags
variable {R E V : Type*}

def tagPhase (q : ℕ) : Phase R E → List (TaggedGate R E)
  | .local gs => gs.map fun g => ⟨g, none, 2*q⟩
  | .cross gs => gs.map fun g => ⟨g.1, some g.2, 2*q+1⟩

def tagged (q : ℕ) : List (Phase R E) → List (TaggedGate R E)
  | [] => []
  | p :: ps => tagPhase q p ++ tagged (q + p.crossCount) ps

theorem tagPhase_gates (q : ℕ) (p : Phase R E) :
    (tagPhase q p).map TaggedGate.gate = p.gates := by
  cases p <;> simp [tagPhase, Phase.gates, List.map_map, Function.comp_def]

theorem tagged_gates (q : ℕ) (ps : List (Phase R E)) :
    (tagged q ps).map TaggedGate.gate = flattenPhases ps := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
      simp only [tagged, List.map_append, tagPhase_gates, ih,
        flattenPhases, List.map_cons, List.flatten_cons]

theorem tagPhase_phase (q : ℕ) (p : Phase R E) (x : TaggedGate R E)
    (hx : x ∈ tagPhase q p) :
    2*q ≤ x.phase ∧ x.phase ≤ 2*(q+p.crossCount) ∧
    (x.phase = 2*(q+p.crossCount) → x.phase % 2 = 0) := by
  cases p with
  | «local» gs =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      simp [Phase.crossCount]
  | cross gs =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      simp only [Phase.crossCount]
      omega

theorem tagged_phase_bounds (q : ℕ) (ps : List (Phase R E)) (x : TaggedGate R E)
    (hx : x ∈ tagged q ps) :
    2*q ≤ x.phase ∧ x.phase ≤ 2*(q+countCrossPhases ps) := by
  induction ps generalizing q with
  | nil => simp [tagged] at hx
  | cons p ps ih =>
      rcases List.mem_append.mp hx with hp | hps
      · have h := tagPhase_phase q p x hp
        simp only [countCrossPhases, List.map_cons, List.sum_cons]
        exact ⟨h.1, by omega⟩
      · have h := ih (q+p.crossCount) hps
        simp only [countCrossPhases, List.map_cons, List.sum_cons] at *
        exact ⟨by omega, by omega⟩

def Ordered (x y : TaggedGate R E) : Prop :=
  x.phase ≤ y.phase ∧ (x.phase = y.phase → x.phase % 2 = 1 →
    Phase.DisjointGates x.gate y.gate ∧ x.edge ≠ y.edge)

theorem tagPhase_ordered (host : R → V) (endpoint : E → Bool → V)
    (q : ℕ) (p : Phase R E) (hv : Phase.Valid host endpoint p) :
    (tagPhase q p).Pairwise Ordered := by
  cases p with
  | «local» gs =>
      simp only [tagPhase, List.pairwise_map, Ordered]
      apply List.pairwise_of_forall
      intro a b
      simp
  | cross gs =>
      have hd := hv.2.1
      have he : gs.Pairwise (fun a b => a.2 ≠ b.2) := by
        exact List.pairwise_map.mp hv.2.2
      rw [tagPhase, List.pairwise_map]
      exact (hd.and he).imp fun h => ⟨le_rfl, fun _ _ => ⟨h.1, by simpa using h.2⟩⟩

theorem tagged_ordered (host : R → V) (endpoint : E → Bool → V)
    (q : ℕ) (ps : List (Phase R E))
    (hv : ∀ p ∈ ps, Phase.Valid host endpoint p) :
    (tagged q ps).Pairwise Ordered := by
  induction ps generalizing q with
  | nil => simp [tagged]
  | cons p ps ih =>
      rw [tagged, List.pairwise_append]
      refine ⟨tagPhase_ordered host endpoint q p (hv p (by simp)),
        ih (q+p.crossCount) (fun p hp => hv p (by simp [hp])), ?_⟩
      intro x hx y hy
      have hx' := tagPhase_phase q p x hx
      have hy' := tagged_phase_bounds (q+p.crossCount) ps y hy
      refine ⟨by omega, ?_⟩
      intro he ho
      have hb : x.phase = 2*(q+p.crossCount) := by omega
      have := hx'.2.2 hb
      omega

/-- A tagged gate still carries exactly the local or physical-edge proof from its block. -/
def LocalData (host : R → V) (endpoint : E → Bool → V) (x : TaggedGate R E) : Prop :=
  match x.edge with
  | none => host x.gate.control = host x.gate.target
  | some e => x.phase % 2 = 1 ∧
      ∃ b, host x.gate.control = endpoint e b ∧ host x.gate.target = endpoint e (!b)

theorem tagPhase_localData (host : R → V) (endpoint : E → Bool → V)
    (q : ℕ) (p : Phase R E) (hv : Phase.Valid host endpoint p)
    (x : TaggedGate R E) (hx : x ∈ tagPhase q p) : LocalData host endpoint x := by
  cases p with
  | «local» gs =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      exact hv g hg
  | cross gs =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      exact ⟨by change (2*q+1)%2=1; omega, hv.1 g hg⟩

theorem tagged_localData (host : R → V) (endpoint : E → Bool → V)
    (q : ℕ) (ps : List (Phase R E))
    (hv : ∀ p ∈ ps, Phase.Valid host endpoint p)
    (x : TaggedGate R E) (hx : x ∈ tagged q ps) : LocalData host endpoint x := by
  induction ps generalizing q with
  | nil => simp [tagged] at hx
  | cons p ps ih =>
      rcases List.mem_append.mp hx with hp | hps
      · exact tagPhase_localData host endpoint q p (hv p (by simp)) x hp
      · exact ih (q+p.crossCount) (fun p hp => hv p (by simp [hp])) hps

end Tags

section ConcreteTags
variable {R E V : Type*} [Fintype R] [DecidableEq R]

def word (ps : List (Phase R E)) : List (Gate R) :=
  (tagged 0 ps).map TaggedGate.gate

theorem word_eq_flatten (ps : List (Phase R E)) : word ps = flattenPhases ps :=
  tagged_gates 0 ps

noncomputable def circuit (ps : List (Phase R E)) :
    Circuit (Fintype.card R) (word ps).length := circuitOfWord (word ps)

def tag (ps : List (Phase R E)) (q : Fin (word ps).length) : TaggedGate R E :=
  (tagged 0 ps).get ⟨q.val, by simpa [word] using q.isLt⟩

@[simp] theorem word_get (ps : List (Phase R E)) (q : Fin (word ps).length) :
    (word ps).get q = (tag ps q).gate := by
  rw [List.get_eq_getElem]
  simp only [word, List.getElem_map, tag, List.get_eq_getElem]

@[simp] theorem circuit_control (ps : List (Phase R E)) (q : Fin (word ps).length) :
    (circuit ps).control q = Fintype.equivFin R (tag ps q).gate.control := by
  change Fintype.equivFin R ((word ps).get q).control = _
  rw [word_get]

@[simp] theorem circuit_target (ps : List (Phase R E)) (q : Fin (word ps).length) :
    (circuit ps).target q = Fintype.equivFin R (tag ps q).gate.target := by
  change Fintype.equivFin R ((word ps).get q).target = _
  rw [word_get]

theorem tag_bounds (ps : List (Phase R E)) (q : Fin (word ps).length) :
    (tag ps q).phase ≤ 2 * countCrossPhases ps := by
  have h := tagged_phase_bounds 0 ps (tag ps q) (List.get_mem _ _)
  simpa using h.2

theorem tag_localData (host : R → V) (endpoint : E → Bool → V)
    (ps : List (Phase R E)) (hv : ∀ p ∈ ps, Phase.Valid host endpoint p)
    (q : Fin (word ps).length) : LocalData host endpoint (tag ps q) :=
  tagged_localData host endpoint 0 ps hv _ (List.get_mem _ _)

theorem tag_ordered (host : R → V) (endpoint : E → Bool → V)
    (ps : List (Phase R E)) (hv : ∀ p ∈ ps, Phase.Valid host endpoint p)
    (q q' : Fin (word ps).length) (h : q < q') : Ordered (tag ps q) (tag ps q') := by
  exact (tagged_ordered host endpoint 0 ps hv).rel_get_of_lt h

theorem tag_phase_mono (host : R → V) (endpoint : E → Bool → V)
    (ps : List (Phase R E)) (hv : ∀ p ∈ ps, Phase.Valid host endpoint p) :
    Monotone (fun q : Fin (word ps).length => (tag ps q).phase) := by
  intro q q' h
  rcases eq_or_lt_of_le h with he | hl
  · subst q'; exact le_rfl
  · exact (tag_ordered host endpoint ps hv q q' hl).1

theorem disjointGates_symm (g h : Gate R) (hd : Phase.DisjointGates g h) :
    Phase.DisjointGates h g :=
  ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩

theorem tag_same_odd (host : R → V) (endpoint : E → Bool → V)
    (ps : List (Phase R E)) (hv : ∀ p ∈ ps, Phase.Valid host endpoint p)
    (q q' : Fin (word ps).length) (hne : q ≠ q')
    (he : (tag ps q).phase = (tag ps q').phase) (ho : (tag ps q).phase % 2 = 1) :
    Phase.DisjointGates (tag ps q).gate (tag ps q').gate ∧
      (tag ps q).edge ≠ (tag ps q').edge := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (tag_ordered host endpoint ps hv q q' hl).2 he ho
  · have h := (tag_ordered host endpoint ps hv q' q hl).2 he.symm (by simpa [he] using ho)
    exact ⟨disjointGates_symm _ _ h.1, h.2.symm⟩

theorem circuit_same_odd_disjoint (host : R → V) (endpoint : E → Bool → V)
    (ps : List (Phase R E)) (hv : ∀ p ∈ ps, Phase.Valid host endpoint p)
    (q q' : Fin (word ps).length) (hne : q ≠ q')
    (he : (tag ps q).phase = (tag ps q').phase) (ho : (tag ps q).phase % 2 = 1)
    (r : Fin (Fintype.card R)) :
    ¬ (((circuit ps).control q = r ∨ (circuit ps).target q = r) ∧
      ((circuit ps).control q' = r ∨ (circuit ps).target q' = r)) := by
  have hd := (tag_same_odd host endpoint ps hv q q' hne he ho).1
  simp only [circuit_control, circuit_target]
  rintro ⟨h | h, h' | h'⟩
  · exact hd.1 ((Fintype.equivFin R).injective (h.trans h'.symm))
  · exact hd.2.1 ((Fintype.equivFin R).injective (h.trans h'.symm))
  · exact hd.2.2.1 ((Fintype.equivFin R).injective (h.trans h'.symm))
  · exact hd.2.2.2 ((Fintype.equivFin R).injective (h.trans h'.symm))

end ConcreteTags

section PhysicalAdapter
variable {R E V : Type*} [Fintype R] [DecidableEq R]

noncomputable def encodedHost (host : R → V) : Fin (Fintype.card R) → V :=
  fun i => host ((Fintype.equivFin R).symm i)

/-- Valid concrete phase blocks supply all local metadata consumed by the metric. -/
noncomputable def layerTags (host : R → V) (endpoint : E → Bool → V)
    (ps : List (Phase R E)) (hv : ∀ p ∈ ps, Phase.Valid host endpoint p) :
    LiLi.PhaseMetric.LayerTags (circuit ps) (fun e => endpoint e false)
      (fun e => endpoint e true) (encodedHost host) (countCrossPhases ps) where
  edge q := (tag ps q).edge
  local_hosts := by
    intro q hq
    have h := tag_localData host endpoint ps hv q
    unfold LocalData at h
    rw [hq] at h
    simpa [encodedHost] using h
  cross_hosts := by
    intro q e he
    have h := tag_localData host endpoint ps hv q
    unfold LocalData at h
    rw [he] at h
    obtain ⟨b,hc,ht⟩ := h.2
    cases b with
    | false =>
        apply Or.inl
        constructor
        · simpa [encodedHost] using hc
        · simpa [encodedHost] using ht
    | true =>
        apply Or.inr
        constructor
        · simpa [encodedHost] using hc
        · simpa [encodedHost] using ht
  phase q := (tag ps q).phase
  phase_mono := tag_phase_mono host endpoint ps hv
  phase_bound := tag_bounds ps
  cross_odd := by
    intro q e he
    have h := tag_localData host endpoint ps hv q
    unfold LocalData at h
    rw [he] at h
    exact h.1
  disjoint := circuit_same_odd_disjoint host endpoint ps hv
  edge_unique := by
    intro q q' e hphase he he'
    by_contra hne
    have h := tag_localData host endpoint ps hv q
    unfold LocalData at h
    rw [he] at h
    exact (tag_same_odd host endpoint ps hv q q' hne hphase h.1).2 (he.trans he'.symm)

#print axioms circuit_execution
#print axioms circuit_permutation
#print axioms tagged_ordered
#print axioms layerTags

end PhysicalAdapter

end LiLi.Generalizations.Code.IntegralPhaseBridge
