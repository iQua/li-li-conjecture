import Apex21Capacity
import Apex21Packing
import Apex21Drawing

namespace Apex21

theorem connected (v : V) : ∃ c, Nonempty (Walk v 0 c) := by
  have pred : ∀ u : V, u ≠ 0 → ∃ e ∈ List.finRange 38, (edge e).2 = u := by decide
  suffices ∀ n : Nat, ∀ u : V, u.val = n → ∃ c, Nonempty (Walk u 0 c) from this _ v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases h : u = 0
    · subst u
      exact ⟨0, ⟨.nil 0⟩⟩
    obtain ⟨e, _, he⟩ := pred u h
    have hl : (edge e).1.val < n := by
      rw [← hu, ← he]
      exact edgeOrder e
    obtain ⟨c, ⟨p⟩⟩ := ih _ hl _ rfl
    refine ⟨price e + c, ⟨.step e (.inr ?_) p⟩⟩
    rw [← he]

theorem integerOptimum :
    Amounts.counts.Feasible (Amounts.counts.allocation 1) 58 60 ∧
    ∀ ps rate, Amounts.counts.Feasible ps rate 60 → rate ≤ 58 := by
  have h := Amounts.counts.exactRouting Amounts.countsUnperforated 1
  simp only [Amounts.counted, Nat.mul_one] at h
  exact h

theorem integerGap (ps : List (Shipment Nat)) : ¬ Amounts.counts.Feasible ps 930 962 := by
  have h := Amounts.counts.noMatchingRoute 1 Amounts.onePositive ps
  simp only [Amounts.counted, Nat.mul_one] at h
  exact h

/-- One connected simple graph, two openings of the same local circuit,
    and a straight embedding after deleting the nonterminal Z. -/
structure Instance : Prop where
  simple : (∀ e, (edge e).1 < (edge e).2) ∧ ((List.finRange 38).map edge).Nodup
  connected : ∀ v, ∃ c, Nonempty (Walk v 0 c)
  demands : (∀ k, (dem k).1 < (dem k).2) ∧ ((List.finRange 9).map dem).Nodup
  nonterminal : ∀ k, (dem k).1 ≠ apex ∧ (dem k).2 ≠ apex
  subdivision : Subdivision.K33 Subdivision.left Subdivision.right Subdivision.inside
  deletion :
    ((List.finRange 21).filter fun v => v != apex).length = 20 ∧
    ((List.finRange 38).filter fun e => decide (Drawing.kept e)).length = 32
  coordinates : ∀ v w, Drawing.point v = Drawing.point w → v = w
  vertexTest : ∀ e v, Drawing.kept e → v ≠ apex →
    Drawing.value (Drawing.line e false) (Drawing.point v) ≠ 0 ∨
      ∃ s, Drawing.oneSide (Drawing.vertical v s) e
  edgeTest : ∀ e f, Drawing.kept e → Drawing.kept f → e ≠ f →
    (∃ s, Drawing.oneSide (Drawing.line e s) f) ∨ (∃ s, Drawing.oneSide (Drawing.line f s) e)
  drawing : ∀ {R : Type} (S : Drawing.Scalars R), Drawing.Straight S
  firstOrder : ((List.finRange 21).map firstRank).Nodup
  firstBackward : ∀ k, firstRank (closed (firstInput k)).2 < firstRank (closed (firstInput k)).1
  firstForward : ∀ s : Slot, 9 ≤ s.val → firstRank (closed s).1 < firstRank (closed s).2
  disjoint : ∀ k, 9 ≤ (slot (.input k)).val
  bijection : (∀ s, slot (cut s) = s) ∧ (∀ p, cut (slot p) = p)
  arcs : ∀ s, arrow (cut s) = closed s
  opening : ∀ s, (closed s).2 < (closed s).1 ↔ ∃ k, cut s = .input k
  localInputs : ∀ s, ∀ t ∈ terms s, (closed t.2).2 = (closed s).1
  gates : ∀ x p, run (observe x) (terms (slot p)) = observe x p
  decoders : ∀ x k, run (observe x) (terms (slot (.input k))) = x k
  reopening : ∀ x, ∃ y, firstPayload y = x ∧ ∀ z, firstPayload z = x → z = y

theorem instanceFacts : Instance where
  simple := ⟨edgeOrder, edgeUnique⟩
  connected := connected
  demands := ⟨demOrder, demUnique⟩
  nonterminal := apexNonterminal
  subdivision := Subdivision.original
  deletion := Drawing.sizes
  coordinates := Drawing.distinct
  vertexTest := Drawing.vertexTest
  edgeTest := Drawing.edgeTest
  drawing := Drawing.straight
  firstOrder := firstOrder
  firstBackward := firstBackward
  firstForward := firstForward
  disjoint := disjointCuts
  bijection := ⟨slotCut, cutSlot⟩
  arcs := arcCut
  opening := cutCriterion
  localInputs := incident
  gates := gateCorrect
  decoders := decode
  reopening := reopening

/-- The symmetric code has rate 465/481 at finite length and supremum one.
    Both statements concern binary protocols with a fixed direction schedule.
    The fractional routing optimum is 29/30 with one shared budget per edge. -/
structure Separation : Prop where
  graph : Instance
  finite : Nonempty (Protocol 930 962)
  strict : 930 * 481 = 465 * 962 ∧ 465 * 30 = 481 * 29 + 1
  linear : ∀ {B : Nat} (x y : Message (2 * B)) t e,
    (pipeline B).send (messageSum x y) t e =
      ((pipeline B).send x t e ^^ (pipeline B).send y t e)
  family : ∀ B, Nonempty (Protocol (2 * B) (2 * (B + 16)))
  limit : ∀ p q : Nat, p < q → ∃ N : Nat, ∀ B ≥ N,
    Nonempty (Protocol (2 * B) (2 * (B + 16))) ∧ p * (2 * (B + 16)) < q * (2 * B)
  cut : ∀ {n r : Nat}, Protocol n r → n ≤ r
  paths : packing.length = 40 ∧ ∀ p ∈ packing,
    0 < p.mass ∧ p.walk.vertices.Nodup ∧ p.cost = dist p.k
  integer : Amounts.counts.Feasible (Amounts.counts.allocation 1) 58 60 ∧
    ∀ ps rate, Amounts.counts.Feasible ps rate 60 → rate ≤ 58
  integerGap : ∀ ps, ¬ Amounts.counts.Feasible ps 930 962
  fractionalUpper : ∀ {W : Type} (L : Amounts W), L.Unperforated → ∀ ps rate cap,
    L.Feasible ps rate cap → L.le (L.copies 30 rate) (L.copies 29 cap)
  fractionalLower : ∀ {W : Type} (L : Amounts W) u,
    L.Feasible (L.allocation u) (L.copies 29 (L.copies 2 u)) (L.copies 30 (L.copies 2 u))
  optimum : ∀ {W : Type} (L : Amounts W), L.Unperforated → ∀ cap,
    (∃ u, L.copies 60 u = cap) →
    ∃ rate ps, L.Feasible ps rate cap ∧ L.copies 30 rate = L.copies 29 cap ∧
      ∀ qs r, L.Feasible qs r cap → L.le r rate
  gap : ∀ {W : Type} (L : Amounts W) u, L.Positive u → ∀ ps,
    ¬ L.Feasible ps (L.copies 930 u) (L.copies 962 u)

theorem apexSeparation : Separation where
  graph := instanceFacts
  finite := finiteCode
  strict := finiteRate
  linear := pipelineLinear
  family := fun B => ⟨pipeline B⟩
  limit := approachesOne
  cut := cutUpper
  paths := packingPaths
  integer := integerOptimum
  integerGap := integerGap
  fractionalUpper := Amounts.ratioUpper
  fractionalLower := Amounts.ratioAttained
  optimum := Amounts.optimum
  gap := Amounts.noMatchingRoute

end Apex21

#print axioms Apex21.apexSeparation
