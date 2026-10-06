import Reduction
import SubdivisionCode
import SubdivisionMetric

/-! Transport of the constructed metric and finite block code to the actual
private two-edge simple subdivision. Connectedness is a separate closure. -/
namespace LiLi.SimpleReduction

open LiLi.WireNetwork LiLi.RoutingMetric LiLi.SubdivisionMetric
open scoped BigOperators

section RealizedMetric
variable {N M L : ℕ} {V E : Type*} (C : Circuit N M)
variable {tail head : E → V} {host : Fin N → V} {cut : E → ℕ}
variable {selected : Finset (Fin M)}
variable (D : LayeredPhysicalRealization C (pt := tail) (ph := head) host cut selected L)

noncomputable def edgeLength (e : C.Edge) : ℤ :=
  (C.time (C.head e) : ℤ) - C.time (C.tail e) + 2 * (wireControlMarks C selected e : ℤ)

def lowerDistance (designated : Finset (Fin N)) (i : Fin N) : ℤ :=
  M + 1 + if i ∈ designated then 2 else 0

theorem edgeLength_nonneg (e : C.Edge) : 0 ≤ edgeLength (selected := selected) C e := by
  have h := C.temporal_edge e
  have hc : (C.time (C.tail e) : ℤ) < C.time (C.head e) := by exact_mod_cast h
  have hn : (0 : ℤ) ≤ wireControlMarks C selected e := Nat.cast_nonneg _
  unfold edgeLength
  omega

theorem lowerDistance_nonneg (designated : Finset (Fin N)) (i : Fin N) :
    0 ≤ lowerDistance (M := M) designated i := by
  unfold lowerDistance
  split_ifs <;> positivity

include D

theorem realized_path_lower (perm : Equiv.Perm (Fin N)) (designated : Finset (Fin N)) (b : ℕ)
    (hd : ∀ i ∈ designated, ∀ p : UWalk tail head (host i) (host (perm i)),
      p.marks cut = 0 → b ≤ p.hops)
    (hgap : 2*L < b) (i : Fin N)
    (p : UWalk C.tail C.head (C.input i) (C.output (perm i))) :
    lowerDistance (M := M) designated i ≤ p.length (edgeLength (selected := selected) C) := by
  have temporal : ∀ e, (C.time (C.tail e) : ℤ) < C.time (C.head e) := by
    intro e; exact_mod_cast C.temporal_edge e
  change ((M : ℤ) + 1 + if i ∈ designated then 2 else 0) ≤
    p.length (fun e => (C.time (C.head e) : ℤ) - C.time (C.tail e) + 2 * (wireControlMarks C selected e : ℤ))
  by_cases hi : i ∈ designated
  · have h := designated_walk_lower (fun v => (C.time v : ℤ)) temporal
      (wireControlMarks C selected) cut b L (hd i hi) hgap
      (fun p hp => concrete_forward_projection C host D.gatePath cut selected D.gate_mark
        D.phase L D.phase_mono D.phase_bound D.gate_hops D.cross_odd D.disjoint
        i (perm i) p hp) p
    simpa only [hi, ite_true, ite_false, Circuit.time_input, Circuit.time_output, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero] using h
  · have h := p.temporal_length_lower (fun v => (C.time v : ℤ)) temporal
      (wireControlMarks C selected)
    simpa only [hi, ite_true, ite_false, Circuit.time_input, Circuit.time_output, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero] using h

/-- The same H/Q certificate holds for every route on the simple subdivision. -/
theorem realized_subdivision_bound (perm : Equiv.Perm (Fin N))
    (designated : Finset (Fin N)) (b : ℕ)
    (hd : ∀ i ∈ designated, ∀ p : UWalk tail head (host i) (host (perm i)),
      p.marks cut = 0 → b ≤ p.hops)
    (hgap : 2*L < b)
    (P : Fin N → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (PrivateSubdivision.subTail C.tail)
      (PrivateSubdivision.subHead C.head) (Sum.inl (C.input i)) (Sum.inl (C.output (perm i))))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hflow : ∀ i p, 0 ≤ flow i p) (hdemand : ∀ i, r ≤ ∑ p, flow i p)
    (hcapacity : ∀ e : C.Edge × Bool,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * ((N : ℝ)*(M+1)+2*designated.card) ≤ (N : ℝ)*(M+1)+4*selected.card := by
  have h := subdivision_fractional_weak_duality C.tail C.head C.input (fun i => C.output (perm i))
    P (edgeLength (selected := selected) C) (lowerDistance (M := M) designated)
    (edgeLength_nonneg C) (lowerDistance_nonneg designated)
    (realized_path_lower C D perm designated b hd hgap)
    route flow r hflow hdemand hcapacity
  have hQ : (∑ e : C.Edge, (edgeLength (selected := selected) C e : ℝ)) =
      (N : ℝ)*(M+1)+4*selected.card := by
    have hz := concrete_metric_budget C selected
    change (∑ e : C.Edge, edgeLength (selected := selected) C e) = (N : ℤ)*(M+1)+4*selected.card at hz
    exact_mod_cast hz
  have hH : (∑ i : Fin N, ((lowerDistance (M := M) designated i : ℤ) : ℝ)) =
      (N : ℝ)*(M+1)+2*designated.card := by
    simp [lowerDistance, Finset.sum_add_distrib, mul_comm, mul_add]
  rwa [hQ,hH] at h

end RealizedMetric

section CompiledInput
open LiLi.InputFamily LiLi.LiftCircuit LiLi.CodeCircuit LiLi.PhaseBridge LiLi.Reduction
open LiLi.PhaseMetric

variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

noncomputable def simpleBlockLength (F : Finset E) : ℕ :=
  (2*((word (swapPhases C)).length+1))*routingQ C F+1

noncomputable def simpleProtocol (F : Finset E) :
    WireCode.BlockProtocol (SubdivisionCode.graph (compiledCircuit C))
      (Fintype.card (FullReg C)) (simpleBlockLength C F)
      (simpleBlockLength C F + 2*((word (swapPhases C)).length+1)) :=
  SubdivisionCode.blockProtocol (compiledCircuit C) (simpleBlockLength C F)
    (compiledPerm C) (compiled_permutation C)

@[simp] theorem simpleProtocol_rate (F : Finset E) :
    ((simpleProtocol C F).rate : ℝ) = (simpleBlockLength C F : ℝ) /
      (simpleBlockLength C F + 2*((word (swapPhases C)).length+1)) := by
  simp [WireCode.BlockProtocol.rate]

theorem compiled_simple_fractional_bound [DecidableEq E]
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b) (hop_gap : 24*T < b)
    (P : Fin (Fintype.card (FullReg C)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk
      (PrivateSubdivision.subTail (compiledCircuit C).tail)
      (PrivateSubdivision.subHead (compiledCircuit C).head)
      (Sum.inl ((compiledCircuit C).input i))
      (Sum.inl ((compiledCircuit C).output (compiledPerm C i))))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hflow : ∀ i p, 0 ≤ flow i p) (hdemand : ∀ i, r ≤ ∑ p, flow i p)
    (hcapacity : ∀ e : (compiledCircuit C).Edge × Bool,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * (routingH C : ℝ) ≤ (routingQ C F : ℝ) := by
  let D := compiledTags C hShared
  have hhop : 2 * countCrossPhases (swapPhases C) < b := by
    rw [count_swapPhases]; omega
  have hb := realized_subdivision_bound (compiledCircuit C) (D.realization F)
    (compiledPerm C) (designated C) b (compiled_deleted_distance C F b hd) hhop
    P route flow r hflow hdemand hcapacity
  have hm : (D.toPhysicalTags.selected F).card ≤ 12*T*F.card := by
    calc
      _ ≤ countCrossPhases (swapPhases C)*F.card := D.cut_gate_count_le F
      _ = 12*T*F.card := by rw [count_swapPhases]
  have hmR : ((D.toPhysicalTags.selected F).card : ℝ) ≤ 12*T*F.card := by exact_mod_cast hm
  simp only [designated_card] at hb
  simp only [routingQ, routingH, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

/-- The constructed simple graph has a finite vector-message protocol strictly
beating all arbitrary-real, shared-capacity fractional routes. The physical
input's existence and output connected-component selection remain separate. -/
theorem simple_protocol_beats_routing [DecidableEq E]
    (hShared : C.SharedCapacity) (F : Finset E) (b : ℕ)
    (hd : G.OwnPairDistanceAtLeast (F : Set E) source sink b)
    (hop_gap : 24*T < b) (cut_gap : 24*T*F.card < Fintype.card I)
    (P : Fin (Fintype.card (FullReg C)) → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk
      (PrivateSubdivision.subTail (compiledCircuit C).tail)
      (PrivateSubdivision.subHead (compiledCircuit C).head)
      (Sum.inl ((compiledCircuit C).input i))
      (Sum.inl ((compiledCircuit C).output (compiledPerm C i))))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hflow : ∀ i p, 0 ≤ flow i p) (hdemand : ∀ i, r ≤ ∑ p, flow i p)
    (hcapacity : ∀ e : (compiledCircuit C).Edge × Bool,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r < ((simpleProtocol C F).rate : ℝ) := by
  have hb := compiled_simple_fractional_bound C hShared F b hd hop_gap
    P route flow r hflow hdemand hcapacity
  have hg := routing_gap C F cut_gap
  have hH : (0 : ℝ) < routingH C := by exact_mod_cast (show 0 < routingH C by omega)
  have hr : r ≤ (routingQ C F : ℝ)/routingH C := (le_div_iff₀ hH).2 hb
  rw [simpleProtocol_rate]
  have sep := Reduction.finite_block_ratio (routingQ C F) (routingH C)
    (2*((word (swapPhases C)).length+1)) hg
  have sep' : (routingQ C F : ℝ)/routingH C <
      (simpleBlockLength C F : ℝ)/(simpleBlockLength C F+2*((word (swapPhases C)).length+1)) := by
    simpa only [simpleBlockLength, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using sep
  exact hr.trans_lt sep'

#print axioms realized_subdivision_bound
#print axioms simpleProtocol
#print axioms compiled_simple_fractional_bound
#print axioms simple_protocol_beats_routing

end CompiledInput

end LiLi.SimpleReduction
