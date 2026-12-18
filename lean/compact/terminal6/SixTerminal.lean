import SixPrimal
import SixFractional
import SixCodeRouting
import SixOriginal

namespace SixTerminal

open SixRouting

/-- Exact upper bound and matching rational witness, expressed by multiplying
    allowable finite packets by a common denominator. The positive instance
    uses 164 packets of each commodity in 42 units of shared capacity. -/
theorem exactScaledRouting :
    (∀ (ps : List Packet) (bits rounds : Nat),
      (∀ k, bits ≤ delivered ps k) →
      (∀ e, edgeUse ps e ≤ rounds * cap e) →
      21 * bits ≤ 82 * rounds) ∧
    (∃ ps : List Packet,
      (∀ k, delivered ps k = 164) ∧
      (∀ e, edgeUse ps e = 42 * cap e)) :=
  ⟨routing_upper, scaled_routing_witness⟩

/-- The arithmetic comparison uses the 12-stream protocol: four independent
    length-1974 streams per demand and 47 rounds of maximum startup delay. -/
theorem finiteRateArithmetic :
    7896 = 4 * 1974 ∧ 2021 = 1974 + 47 ∧
    7896 * 43 = 168 * 2021 ∧
    164 * 21 = 82 * 42 ∧
    82 * 2021 < 21 * 7896 := by decide

/-- The finite protocol and matching separated rate apply to this identical
    24-vertex, 44-edge, six-distinct-terminal network. -/
theorem strict_binary_coding_over_routing :
    terminals.Nodup ∧
    (∀ v : V, ∃ e : E, v = (edge e).1 ∨ v = (edge e).2) ∧
    (∀ w : Fin 94, SixCode.localOK w = true ∧
      SixCode.pastChecked w = true ∧ SixCode.originalCheck w = true) ∧
    (∀ v : Fin 106, SixCode.ownOrWire v = true) ∧
    (∀ (x : SixCode.Inputs) (w : Fin 94) (t : Nat),
      SixCode.encode x (w.val + 12) t =
        SixCode.ev (SixCode.encode x) (SixCode.gate (w.val + 12)) t) ∧
    (∀ (x : SixCode.Inputs) (w : Fin 94) (t : Nat),
      SixCode.encode x (w.val + 12) t =
        SixCode.rawGate (SixCode.encode x) (fun u => SixCode.inverse9 (SixCode.encode x u))
          (SixCode.original (w.val + 12)) t) ∧
    (∀ (x : SixCode.Inputs) (j : Fin 12) (t : Nat),
      SixCode.encode x j.val t = x j.val t) ∧
    (∀ e : E, SixCode.edgeLoad e = cap e) ∧
    (∀ j : Fin 12,
      SixCode.site j.val = [(dem (SixCode.flowOf j)).1.val] ∧
      SixCode.receiveSite (SixCode.endAt j.val) = (dem (SixCode.flowOf j)).2.val) ∧
    (∀ (x : SixCode.Inputs) (j : Fin 12) (t : Fin 1974),
      SixCode.delayAt j.val + t.val < 2021 ∧
      SixCode.encode (SixCode.finiteInput x) (SixCode.endAt j.val)
        (SixCode.delayAt j.val + t.val) = x j.val t.val) ∧
    (∀ (ps : List Packet) (bits rounds : Nat),
      (∀ k, bits ≤ delivered ps k) →
      (∀ e, edgeUse ps e ≤ rounds * cap e) →
      21 * bits ≤ 82 * rounds) ∧
    (∃ ps : List Packet,
      (∀ k, delivered ps k = 164) ∧
      (∀ e, edgeUse ps e = 42 * cap e)) ∧
    82 * 2021 < 21 * 7896 :=
  ⟨six_distinct_terminals.1, all_vertices_used,
   fun w => ⟨SixCode.allLocal w, SixCode.allPast w, SixCode.originalLocalPast w⟩, SixCode.eachOwnOrWire,
   SixCode.gateCorrect, SixCode.originalCircuit, SixCode.nativeInput,
   SixCode.capacityExact, SixCode.correctDemand, SixCode.decodeIn2021,
   exactScaledRouting.1, exactScaledRouting.2, finiteRateArithmetic.2.2.2.2⟩

theorem exactFractionalUpper {W : Type} (L : Amounts W)
    (ps : List (FractionalPacket W)) (r u : W)
    (demands : ∀ k, L.le r (L.fractionalServed ps k))
    (caps : ∀ e, L.le (L.fractionalUsed ps e) (L.copies (cap e) u)) :
    L.le (L.copies 21 r) (L.copies 82 u) :=
  L.fractional_routing_upper ps r u demands caps

end SixTerminal

#print axioms SixTerminal.exactScaledRouting
#print axioms SixTerminal.finiteRateArithmetic

#print axioms SixTerminal.strict_binary_coding_over_routing

#print axioms SixTerminal.exactFractionalUpper
