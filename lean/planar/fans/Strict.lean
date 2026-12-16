import Xor
import Matching
import Drawing

namespace ThreeFans

/-- Strict separation under the addition and order laws in Amounts.lean.
A positive bit unit pays strictly more for one more bit. -/
theorem no_fractional_routing (G : Network) (hp : G.PriceChecks)
    (margin : G.slots * (G.batches+3) < G.cost * G.batches)
    {W : Type} (L : Amounts W) (bit : W)
    (positive : ∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit))
    (ps : List (Shipment W)) :
    ¬ L.feasible G ps (L.copies G.batches bit) (L.copies (G.batches+3) bit) := by
  intro h
  have hb := L.routing_bound G hp ps _ _ h
  rw [L.copies_mul, L.copies_mul] at hb
  exact positive _ (L.trans (L.copies_mono margin bit) hb)

/-- The hypotheses to be checked on the finite tables. -/
structure Certificate (G : Network) : Prop where
  active : G.inputs > 0 ∧ G.batches > 0
  drawing : DrawingChecks G
  code : CodeChecks G
  price : G.PriceChecks
  paths : MatchingChecks G
  margin : G.slots * (G.batches+3) < G.cost * G.batches

/-- Conclusions on a common instance. Inputs in different batches
are arbitrary and independent. The last stage is free local decoding.
The drawing component consists of the exact straight-segment tests. -/
structure Separation (G : Network) : Prop where
  active : G.inputs > 0 ∧ G.batches > 0
  drawing : DrawingChecks G
  layout : G.demands.size = G.inputs ∧ G.program.size = G.size ∧
    (edgeSlots G.links).length = G.slots
  locations : ∀ i < G.inputs, terminals G G.program G.demands i = true
  gates : ∀ i < G.size, checkGate G G.program i = true
  origin : ∀ x i, i < G.inputs → value G x i = x i
  execute : ∀ x i, G.inputs ≤ i → i < G.size →
    value G x i = sumBits (value G x) (atLabel G.program i).args
  causal : ∀ b i j, G.inputs ≤ i → i < G.size → j ∈ (atLabel G.program i).args →
    j < G.outputs ∧ (atLabel G.program j).dst = (atLabel G.program i).src ∧
    timeAt G b j < timeAt G b i
  recover : ∀ (xs : Nat → Nat → Bool) (b i : Nat), b < G.batches → i < G.inputs →
    value G (xs b) (G.outputs+i) = xs b i
  rounds : ∀ b i : Nat, b < G.batches → G.inputs ≤ i → i < G.outputs →
    1 ≤ timeAt G b i ∧ timeAt G b i ≤ G.batches+3
  no_conflict : ∀ b c i, timeAt G b i = timeAt G c i → b = c
  capacity : (physical G G.program).map wireKey = edgeSlots G.links
  matching : whole.feasible G G.matching (2*G.slots) (2*G.cost)
  upper : ∀ {W : Type} (L : Amounts W) ps r u, L.feasible G ps r u →
    L.le (L.copies G.cost r) (L.copies G.slots u)
  margin : G.slots * (G.batches+3) < G.cost * G.batches
  impossible : ∀ {W : Type} (L : Amounts W) (bit : W),
    (∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit)) →
    ∀ ps, ¬ L.feasible G ps (L.copies G.batches bit) (L.copies (G.batches+3) bit)

theorem finite_gap (G : Network) (h : Certificate G) : Separation G where
  active := h.active
  drawing := h.drawing
  layout := ⟨h.code.demands, h.code.length, h.code.physical_length⟩
  locations := ends G h.code
  gates := checked G h.code
  origin := input_value G
  execute := value_eq G h.code
  causal := local_and_earlier G h.code
  recover := fun xs b i _ hi => output_value G h.code (xs b) i hi
  rounds := fun b i => within_rounds G h.code G.batches b i
  no_conflict := slot_injective G
  capacity := h.code.slots
  matching := matching_feasible G h.paths
  upper := fun L => L.routing_bound G h.price
  margin := h.margin
  impossible := fun L bit => no_fractional_routing G h.price h.margin L bit

#print axioms finite_gap

end ThreeFans
