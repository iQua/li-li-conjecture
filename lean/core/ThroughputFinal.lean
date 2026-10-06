import ThroughputOne
import CompleteReduction

/-! Exact throughput-one adapter for the specific connected simple witness
selected by the actual separation constructor. No capacity hypothesis is added. -/
namespace LiLi.ThroughputFinal
open LiLi.InputFamily LiLi.WireCode LiLi.ComponentCode LiLi.ComponentMetric
open LiLi.ConnectedWitness LiLi.ThroughputOne
open scoped BigOperators

section ComponentFamily
variable {V E : Type*} {G : EdgeGraph V E} {K B duration : ℕ}
  (D : BlockProtocol G K B duration) (A : V → Prop) [DecidablePred A]
  (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))
  (inside : ∀ i, A (D.sessionSource i) → A (D.sessionSink i))

theorem component_family_throughput_one
    (leaves : ∀ i, LeafData G (D.sessionSource i)) (delay : ℕ)
    (codes : ∀ n : ℕ, ∃ C : CausalBinaryCode G
      (fun i : Fin n × Fin K => D.sessionSource i.2)
      (fun i : Fin n × Fin K => D.sessionSink i.2) (n+delay), C.SharedCapacity)
    (j : Fin (Fintype.card (SelectedSession D A))) :
    IsLUB (achievableRates (graph A closed)
      (ComponentCode.blockProtocol D A closed inside).sessionSource
      (ComponentCode.blockProtocol D A closed inside).sessionSink) 1 := by
  classical
  let R := ComponentCode.blockProtocol D A closed inside
  let L := LeafData.restrict A closed (R.sessionSource j) (leaves (selectedAt D A j).1)
  have away : R.sessionSink j ≠ R.sessionSource j := by
    intro h
    have hv := congrArg Subtype.val h
    have hp : ((selectedAt D A j).1,true) = ((selectedAt D A j).1,false) :=
      D.terminals_injective hv
    simp at hp
  apply isLUB_one _ _ _ j L away delay
  intro n
  obtain ⟨C,hShared⟩ := codes n
  let Dn : BlockProtocol G K n (n+delay) := {
    sessionSource := D.sessionSource
    sessionSink := D.sessionSink
    terminals_injective := D.terminals_injective
    code := C
    shared := hShared }
  exact ⟨(ComponentCode.blockProtocol Dn A closed inside).code,
    (ComponentCode.blockProtocol Dn A closed inside).shared⟩

end ComponentFamily

section Certificate
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : EdgeGraph V E} {K B duration : ℕ}
  (D : BlockProtocol G K B duration) (hB : 0 < B) (hT : 0 < duration)
  (simple : ∀ a b : E,
    ((G.endpoint a false = G.endpoint b false ∧ G.endpoint a true = G.endpoint b true) ∨
     (G.endpoint a false = G.endpoint b true ∧ G.endpoint a true = G.endpoint b false)) → a = b)
  (pairs_connected : ∀ i, (G.deleted (∅ : Set E)).Reachable (D.sessionSource i) (D.sessionSink i))
  (ell : E → ℤ) (dist : Fin K → ℝ) (hell : ∀ e, 0 ≤ ell e) (hdist : ∀ i, 0 ≤ dist i)
  (hpaths : ∀ i, ∀ p : LiLi.RoutingMetric.UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true)
    (D.sessionSource i) (D.sessionSink i), dist i ≤ (p.length ell : ℝ))
  (hgap : (∑ e, (ell e : ℝ)) < (D.rate : ℝ)*∑ i, dist i)

set_option maxHeartbeats 2000000 in
theorem fromCertificate_throughput_one
    (leaves : ∀ i, LeafData G (D.sessionSource i)) (delay : ℕ)
    (codes : ∀ n : ℕ, ∃ C : CausalBinaryCode G
      (fun i : Fin n × Fin K => D.sessionSource i.2)
      (fun i : Fin n × Fin K => D.sessionSink i.2) (n+delay), C.SharedCapacity) :
    let W := fromCertificate D hB hT simple pairs_connected ell dist hell hdist hpaths hgap
    IsLUB (achievableRates W.graph W.protocol.sessionSource W.protocol.sessionSink) 1 := by
  classical
  let root := Classical.choose (exists_root_surplus G D.sessionSource ell dist (D.rate : ℝ) hell hgap)
  let A := component G root
  let inside : ∀ i, A (D.sessionSource i) → A (D.sessionSink i) := fun i hi => hi.trans (pairs_connected i)
  let W := fromCertificate D hB hT simple pairs_connected ell dist hell hdist hpaths hgap
  let j : Fin (Fintype.card (SelectedSession D A)) := ⟨0,W.sessions_pos⟩
  exact component_family_throughput_one D A (component_closed G root) inside leaves delay codes j

end Certificate

section CompiledInput
open LiLi.Reduction LiLi.SimpleReduction LiLi.CompleteReduction
open LiLi.LiftCircuit LiLi.PhaseBridge LiLi.CodeCircuit
variable {V E I : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

set_option maxHeartbeats 4000000 in
theorem counterexampleOfInput_throughput_one
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24*T < b) (cut_gap : 24*T*F.card < Fintype.card I) :
    let W := counterexampleOfInput C hShared F b hd hop_gap cut_gap
    IsLUB (achievableRates W.graph W.protocol.sessionSource W.protocol.sessionSink) 1 := by
  classical
  unfold counterexampleOfInput
  apply fromCertificate_throughput_one (delay := 2*((word (swapPhases C)).length+1))
  · intro i
    exact subdivisionSourceLeaf (compiledCircuit C) i
  · intro n
    exact ⟨SubdivisionCode.finiteBlockCode (compiledCircuit C) n (compiledPerm C) (compiled_permutation C),
      SubdivisionCode.finiteBlockCode_shared (compiledCircuit C) n (compiledPerm C) (compiled_permutation C)⟩

end CompiledInput

#print axioms component_family_throughput_one
#print axioms fromCertificate_throughput_one
#print axioms counterexampleOfInput_throughput_one

end LiLi.ThroughputFinal
