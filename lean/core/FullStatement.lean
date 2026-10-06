import FinalTheorem
import ThroughputFinal

/-! The finite connected/simple counterexample statement together with exact
binary-linear fixed-schedule coding throughput one, expressed as an IsLUB. -/
namespace LiLi.FullStatement

open LiLi.InputFamily LiLi.ConnectedWitness LiLi.CompleteReduction
open LiLi.FinalTheorem LiLi.PathCompleteness LiLi.ThroughputOne LiLi.ThroughputFinal
attribute [local instance] Classical.propDecidable

theorem protocol_rate_achievable (W : FiniteSeparation) :
    (W.protocol.rate : ℝ) ∈ achievableRates W.graph W.protocol.sessionSource W.protocol.sessionSink := by
  refine ⟨W.bits,W.duration,W.protocol.code,W.protocol.shared,?_⟩
  simp [WireCode.BlockProtocol.rate]

theorem routingBound_lt_one (W : FiniteSeparation)
    (h : IsLUB (achievableRates W.graph W.protocol.sessionSource W.protocol.sessionSink) 1) :
    W.routingBound < 1 :=
  W.routingBound_lt.trans_le (h.1 (protocol_rate_achievable W))

/-- Fully instantiated statement in the explicitly defined model. The witness
has finite connected simple graph, unit shared edge capacities, distinct
terminal pairs, exact binary-linear throughput one, a uniform routing bound
below one, and a particular finite block code that fractional routing cannot
match. No construction or certificate premises remain. -/
theorem exists_connected_simple_throughput_separation :
    ∃ W : FiniteSeparation,
      IsLUB (achievableRates W.graph W.protocol.sessionSource W.protocol.sessionSink) 1 ∧
      W.routingBound < 1 ∧
      ¬ FractionalFeasible
        (tail := fun e => W.graph.endpoint e false) (head := fun e => W.graph.endpoint e true)
        W.protocol.sessionSource W.protocol.sessionSink (fun _ => 1) (W.protocol.rate : ℝ) := by
  classical
  obtain ⟨D,C,hshared,hd,hcard⟩ := exists_h3_shared_input
  have hf : 0 < D.cut.card := Finset.card_pos.mpr D.cut_nonempty
  have hcut : 24*13122*D.cut.card < Fintype.card D.I := by nlinarith
  have hhop : 24*13122 < 390625 := by norm_num
  let W := counterexampleOfInput C hshared D.cut 390625 hd hhop hcut
  have hlub : IsLUB (achievableRates W.graph W.protocol.sessionSource W.protocol.sessionSink) 1 :=
    counterexampleOfInput_throughput_one C hshared D.cut 390625 hd hhop hcut
  exact ⟨W,hlub,routingBound_lt_one W hlub,no_fractional_routing_at_code_rate W⟩

#print axioms exists_connected_simple_throughput_separation

end LiLi.FullStatement
