import Subcubic142Checks
import Subcubic344Checks
import SubcubicProtocol
import SubcubicShape

/-!
Each theorem uses a single graph for the code, the schedule, the routing
inequality and the matching path allocation. Rounds and bits are counted
per session, with one bit per undirected edge per round.
-/

namespace Subcubic

namespace Net

structure Separation (g : Net) (ps : List (Packet Nat))
    (n m k w scale bits rounds : Nat) : Prop where
  counts : g.size = n ∧ g.physical.length = m ∧ g.demand.length = k ∧ g.width = w
  shape : g.Shape
  localCode : g.LocalCode
  decodes : g.Decodes
  protocol : ∀ B, g.BinaryProtocol B (B*w) ((B+60)*w)
  finite : g.BinaryProtocol 1621 bits rounds
  routing : g.Upper scale
  matching : g.Packing ps
  strict : 27 * rounds < 28 * bits
  noMatchingRoute : ∀ qs : List (Packet Nat),
    (∀ p ∈ qs, g.legal p.2 = true) →
    (∀ d ∈ g.demand, bits ≤ bill natural (orders qs) d) →
    (∀ e ∈ g.physical, bill natural (uses qs) e ≤ rounds) → False

theorem certify {g : Net} {ps : List (Packet Nat)} {n m k w scale : Nat}
    (counts : g.size = n ∧ g.physical.length = m ∧ g.demand.length = k ∧ g.width = w)
    (geom : g.geometry = true) (time : g.timeOK = true) (ports : g.boundaryRows = true)
    (rows : g.localRows = true) (prices : g.dual scale = true)
    (paths : g.packingOK ps = true) (pos : 0 < scale) :
    g.Separation ps n m k w scale (1621*w) (1681*w) := by
  have hw := (Bool.and_eq_true _ _).mp time |>.1
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  have claim (B : Nat) : g.BinaryProtocol B (B*w) ((B+60)*w) := by
    rw [← counts.2.2.2]
    exact protocol hw (localCode rows) (decodes ports) (schedule time) B
  have gap : 27*(1681*w) < 28*(1621*w) := by
    rw [counts.2.2.2] at hw
    omega
  refine ⟨counts, shape geom, localCode rows, decodes ports, claim, claim 1621,
    upper prices, packing paths, gap, ?_⟩
  intro qs legal served capacity
  have bound := upper prices natural qs _ _ legal served capacity
  change natural.copies (28*scale) (1621*w) ≤ natural.copies (27*scale) (1681*w) at bound
  rw [nat_copies, nat_copies, Nat.mul_comm 28, Nat.mul_comm 27,
    Nat.mul_assoc, Nat.mul_assoc] at bound
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left gap pos)) bound

end Net

theorem strict_binary_coding_over_routing_142 :
    graph142.Separation paths142 142 191 11 2 2 3242 3362 :=
  Net.certify counts142 geometry142 time142 ports142 rows142 dual142 packing142 (by decide)

theorem strict_binary_coding_over_routing_344 :
    graph344.Separation paths344 344 472 22 1 4 1621 1681 :=
  Net.certify counts344 geometry344 time344 ports344 rows344 dual344 packing344 (by decide)

end Subcubic

#print axioms Subcubic.strict_binary_coding_over_routing_142
#print axioms Subcubic.strict_binary_coding_over_routing_344
