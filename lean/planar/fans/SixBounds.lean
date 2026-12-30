import FlowScale
import SixPaired
import SixRoutes

namespace SixFans
open ThreeFans

set_option maxRecDepth 65536

variable {W : Type} {a : Nat}

/-- Each demand thirteenth requires volume r. Each capacity eighty-third
allows volume u. All walks, including repeated traversals, share the
undirected edge budget. -/
def WeightedFeasible (L : Amounts W) (a : Nat) (ps : List (Shipment W)) (r u : W) : Prop :=
  (∀ p ∈ ps, p.valid supply = true) ∧
  (∀ i ∈ supply.ids, L.le (L.copies (wt a 13 i) r) (L.served ps i)) ∧
  (∀ e ∈ supply.links, L.le (L.used supply ps (edgeKey e)) (L.copies e.cap u))

theorem weight_pos (ha : a = 1 ∨ a = 12) (i : Nat) (hi : i ∈ supply.ids) :
    0 < wt a 13 i := by
  have h := matched true i (List.mem_range.mp hi)
  obtain ⟨_, _, _, _, _, hA, hB⟩ := h
  rcases ha with rfl | rfl
  · exact hA
  · exact hB

theorem WeightedFeasible.feasible {L : Amounts W} {ps : List (Shipment W)} {r u : W}
    (h : WeightedFeasible L a ps r u) (ha : a = 1 ∨ a = 12) :
    L.feasible supply ps r u := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro i hi
  have k := L.copies_mono (show 1 ≤ wt a 13 i from weight_pos ha i hi) r
  have one : L.copies 1 r = r := by rw [Amounts.succ]; exact L.right _
  rw [one] at k
  exact L.trans k (h.2.1 i hi)

theorem weighted_upper (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (ps : List (Shipment W)) (r u : W) (h : WeightedFeasible L a ps r u) :
    L.le (L.copies 7800 r) (L.copies 49725 u) := by
  have eq : bill a 13 = 7800 := by
    rcases ha with rfl | rfl
    · exact budgets.2.1
    · exact budgets.2.2.1
  have bound := weighted_bound L a 13 ps r u h.1 h.2.1 h.2.2
  rw [eq] at bound
  exact bound

/-- Reflection of order under multiplication by a positive integer holds
for nonnegative real weights. Here 7800 = 975·8 and 49725 = 975·51. -/
theorem reduced_upper (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (reflect : ∀ x y, L.le (L.copies 975 x) (L.copies 975 y) → L.le x y)
    (ps : List (Shipment W)) (r u : W) (h : WeightedFeasible L a ps r u) :
    L.le (L.copies 8 r) (L.copies 51 u) := by
  apply reflect
  rw [L.copies_mul, L.copies_mul]
  exact weighted_upper ha L ps r u h

def PositiveUnit (L : Amounts W) (v : W) : Prop :=
  ∀ k, ¬ L.le (L.copies (k+1) v) (L.copies k v)

/-- A common throughput of p/q assigns 83p units to a demand thirteenth
and 13q units to a capacity eighty-third. -/
def AtRate (L : Amounts W) (a : Nat) (ps : List (Shipment W)) (p q : Nat) (v : W) : Prop :=
  WeightedFeasible L a ps (L.copies (83*p) v) (L.copies (13*q) v)

theorem scaled_upper (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (v : W) (pos : PositiveUnit L v) (ps : List (Shipment W)) (n t : Nat)
    (h : WeightedFeasible L a ps (L.copies n v) (L.copies t v)) : 8*n ≤ 51*t := by
  have bound := weighted_upper ha L ps _ _ h
  rw [L.copies_mul, L.copies_mul] at bound
  have hle : 7800*n ≤ 49725*t := by
    apply Nat.le_of_not_lt
    intro lt
    exact pos _ (L.trans (L.copies_mono lt v) bound)
  omega

theorem rate_upper (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (v : W) (pos : PositiveUnit L v) (ps : List (Shipment W)) (p q : Nat)
    (h : AtRate L a ps p q v) : 664*p ≤ 663*q := by
  have k := scaled_upper ha L v pos ps (83*p) (13*q) h
  omega

theorem above_optimum (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (v : W) (pos : PositiveUnit L v) (p q : Nat) (higher : 663*q < 664*p)
    (ps : List (Shipment W)) : ¬ AtRate L a ps p q v :=
  fun h => Nat.not_lt_of_le (rate_upper ha L v pos ps p q h) higher

theorem no_routing_A (L : Amounts W) (v : W) (pos : PositiveUnit L v)
    (ps : List (Shipment W)) : ¬ AtRate L 1 ps 1990 1993 v :=
  above_optimum (Or.inl rfl) L v pos 1990 1993 (by decide) ps

private theorem whole_total {X : Type} (xs : List X) (f : X → Nat) :
    whole.total xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Amounts.cons, ih, List.map_cons, List.sum_cons]; rfl

private theorem pure_served (R : Allocation) (hp : R.coded = false) (i : Nat) :
    whole.served R.paths i = delivered R i := by
  rw [Amounts.served, whole_total, delivered, codeVol, hp]
  rfl

private theorem pure_used (R : Allocation) (hp : R.coded = false) (e : Edge) :
    whole.used supply R.paths (edgeKey e) = load R e := by
  rw [Amounts.used, whole_total, load, codeLoad, hp]
  simp only [whole_copies, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- A path allocation with denominator 664m realizes 51m units per
demand thirteenth and uses at most 8m units per capacity eighty-third. -/
private theorem pure_bounds (R : Allocation) (h : Checked R)
    (uncoded : R.coded = false) (hb : R.b = 13) (hn : R.num = 663)
    (hd : R.den = 664) (m : Nat) (hm : R.d = 664*m) :
    (∀ i ∈ supply.ids, whole.served R.paths i = wt R.a 13 i * (51*m)) ∧
    (∀ e ∈ supply.links, whole.used supply R.paths (edgeKey e) ≤ e.cap * (8*m)) := by
  constructor
  · intro i hi
    have hdel := endpoint R h i (List.mem_range.mp hi)
    rw [hb, hn, hd, hm] at hdel
    rw [pure_served R uncoded]
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 13 * 664)
    rw [← Nat.mul_assoc, hdel, show 663 = 51 * 13 by decide]
    ac_rfl
  · intro e he
    have hcap := capacity R h e he
    rw [hm, show 664 = 83 * 8 by decide] at hcap
    rw [pure_used R uncoded]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 83)
    exact Nat.le_trans hcap (Nat.le_of_eq (by ac_rfl))

private theorem pure_feasible (R : Allocation) (h : Checked R)
    (uncoded : R.coded = false) (hb : R.b = 13) (hn : R.num = 663)
    (hd : R.den = 664) (m : Nat) (hm : R.d = 664*m) :
    WeightedFeasible whole R.a R.paths (51*m) (8*m) := by
  have k := pure_bounds R h uncoded hb hn hd m hm
  refine ⟨fun p hp => (legal R h p hp).1, ?_, ?_⟩
  · intro i hi
    rw [whole_copies, k.1 i hi]
    exact whole.refl _
  · intro e he
    rw [whole_copies]
    exact k.2 e he

theorem flow_A : WeightedFeasible whole 1 sameA.paths (51*24) (8*24) :=
  pure_feasible sameA routeA rfl rfl rfl rfl 24 rfl

theorem flow_B : WeightedFeasible whole 12 sameB.paths (51*2) (8*2) :=
  pure_feasible sameB routeB rfl rfl rfl rfl 2 rfl

theorem WeightedFeasible.rescale {ps : List (Shipment Nat)} {n t : Nat}
    (h : WeightedFeasible whole a ps n t) (L : Amounts W) (v : W) :
    WeightedFeasible L a (ps.map (rescalePath L v)) (L.copies n v) (L.copies t v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h.1 p' hp'
  · intro i hi
    have hi' := h.2.1 i hi
    rw [whole_copies] at hi'
    rw [rescale_served, L.copies_mul]
    exact L.copies_mono hi' v
  · intro e he
    have he' := h.2.2 e he
    rw [whole_copies] at he'
    rw [rescale_used, L.copies_mul]
    exact L.copies_mono he' v

theorem WeightedFeasible.reduce {L : Amounts W} {ps : List (Shipment W)} {r s u : W}
    (h : WeightedFeasible L a ps r u) (hs : L.le s r) :
    WeightedFeasible L a ps s u := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro i hi
  exact L.trans (L.total_le _ _ _ (fun _ _ => hs)) (h.2.1 i hi)

/-- A common integral normalization of the two path allocations. -/
theorem matching_flow (ha : a = 1 ∨ a = 12) (L : Amounts W) (v : W) :
    ∃ ps, WeightedFeasible L a ps (L.copies (51*24) v) (L.copies (8*24) v) := by
  rcases ha with rfl | rfl
  · exact ⟨_, flow_A.rescale L v⟩
  · have h := flow_B.rescale L (L.copies 12 v)
    rw [L.copies_mul, L.copies_mul] at h
    exact ⟨_, h⟩

/-- The common scale 192 suffices for both allocations and all rates p/q. -/
theorem rate_lower (ha : a = 1 ∨ a = 12) (L : Amounts W) (v : W)
    (p q : Nat) (h : 664*p ≤ 663*q) :
    ∃ ps, AtRate L a ps p q (L.copies 192 v) := by
  obtain ⟨ps, flow⟩ := matching_flow ha L (L.copies (13*q) v)
  rw [L.copies_mul, L.copies_mul] at flow
  refine ⟨ps, ?_⟩
  unfold AtRate
  rw [L.copies_mul, L.copies_mul, show 13*q*192 = 8*24*(13*q) by omega]
  exact flow.reduce (L.copies_mono (by omega) v)

/-- On a common scale the upper and lower statements use exactly the
same demand and capacity units. The path masses themselves are unrestricted. -/
theorem rate_iff_on_scale (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (v : W) (pos : PositiveUnit L v) (p q : Nat) :
    (∃ ps, AtRate L a ps p q (L.copies 192 v)) ↔ 664*p ≤ 663*q := by
  constructor
  · rintro ⟨ps, flow⟩
    unfold AtRate at flow
    rw [L.copies_mul, L.copies_mul] at flow
    have := scaled_upper ha L v pos ps _ _ flow
    omega
  · exact rate_lower ha L v p q

/-- All path masses in a finite rational routing have a common denominator. -/
def RationalRouting (a p q : Nat) : Prop :=
  0 < q ∧ ∃ v : Nat, 0 < v ∧ ∃ ps, AtRate whole a ps p q v

theorem whole_positive {v : Nat} (hv : 0 < v) : PositiveUnit whole v := by
  intro k
  rw [whole_copies, whole_copies]
  exact Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hv)

theorem routing_iff (ha : a = 1 ∨ a = 12) (p q : Nat) :
    RationalRouting a p q ↔ 0 < q ∧ 664*p ≤ 663*q := by
  constructor
  · rintro ⟨hq, v, hv, ps, h⟩
    exact ⟨hq, rate_upper ha whole v (whole_positive hv) ps p q h⟩
  · rintro ⟨hq, h⟩
    refine ⟨hq, whole.copies 192 1, ?_, rate_lower ha whole 1 p q h⟩
    rw [whole_copies]
    decide

private theorem hops_length (u : Nat) (vs : List Nat) : (Network.hops u vs).length = vs.length := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp only [Network.hops, List.length_cons, ih]

private theorem served_path (ps : List (Shipment Nat)) (i : Nat)
    (h : 0 < whole.served ps i) : ∃ p ∈ ps, p.k = i := by
  induction ps with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons p ps ih =>
    by_cases eq : i = p.k
    · exact ⟨p, List.mem_cons_self, eq.symm⟩
    · change 0 < (if i = p.k then p.mass else 0) + whole.served ps i at h
      rw [ite_eq_right eq, Nat.zero_add] at h
      obtain ⟨p', hp', h'⟩ := ih h
      exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩

/-- The common price table is the exact hop distance on all 168 pairs. -/
def ShortestPrices : Prop :=
  ∀ i ∈ supply.ids,
    (∀ vs, supply.legal i vs = true → supply.price i ≤ vs.length) ∧
    (∃ vs, supply.legal i vs = true ∧ vs.length = supply.price i)

theorem shortest_prices : ShortestPrices := by
  intro i hi
  constructor
  · intro vs h
    have bound := (supply.distance prices i vs h).2.2
    rwa [hops_length] at bound
  · have pos := weight_pos (Or.inl rfl : 1 = 1 ∨ 1 = 12) i hi
    have hs := flow_A.2.1 i hi
    rw [whole_copies] at hs
    obtain ⟨p, hp, rfl⟩ := served_path sameA.paths i
      (Nat.lt_of_lt_of_le (Nat.mul_pos pos (by decide : 0 < 51*24)) hs)
    have good := legal sameA routeA p hp
    exact ⟨p.tail, good.1, good.2.2.2⟩

/-- If the graph is used for t rounds and n bits are sent per demand
thirteenth, the throughput in the original units is 13n/(83t). -/
theorem physical_rate_upper (ha : a = 1 ∨ a = 12) (L : Amounts W)
    (v : W) (pos : PositiveUnit L v) (ps : List (Shipment W)) (n t : Nat)
    (h : WeightedFeasible L a ps (L.copies n v) (L.copies t v)) :
    664*(13*n) ≤ 663*(83*t) := by
  have := scaled_upper ha L v pos ps n t h
  omega

theorem no_routing_A_scaled (L : Amounts W) (v : W) (pos : PositiveUnit L v)
    (n t : Nat) (ht : 0 < t) (rate : 1990*(83*t) ≤ 1993*(13*n)) (ps : List (Shipment W)) :
    ¬ WeightedFeasible L 1 ps (L.copies n v) (L.copies t v) := by
  intro h
  have := physical_rate_upper (Or.inl rfl) L v pos ps n t h
  omega

/-- The singleton cut has 11·83 bits of capacity per round. Its two
directions carry 11·13 demand thirteenths in total. -/
theorem single_cut_bound (n t : Nat)
    (p : Dialog (Fin (2^(outgoing single 1 13*n))) (Fin (2^(incoming single 1 13*n))))
    (h : ∀ x y, p.ok x y) (budget : p.depth ≤ cutCost single*t) :
    13*n ≤ 83*t := by
  have k := Nat.le_trans (p.converse h) budget
  rw [← Nat.add_mul] at k
  change crossing single 1 13 * n ≤ cutCost single * t at k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cost, crossed, _⟩ := budgets
  rw [crossed, cost] at k
  omega

/-- A binary two-way zero-error cut converse in the original units. -/
def CutRateBound (inside : Nat → Bool) (a p q : Nat) : Prop :=
  ∀ n t (d : Dialog (Fin (2^(outgoing inside a 13*n))) (Fin (2^(incoming inside a 13*n)))),
    (∀ x y, d.ok x y) → d.depth ≤ cutCost inside*t → q*(13*n) ≤ p*(83*t)

theorem cut_A : CutRateBound single 1 1 1 := by
  intro n t d ok budget
  simpa only [Nat.one_mul] using single_cut_bound n t d ok budget

theorem cut_B : CutRateBound chosen 12 663 664 := by
  intro n t d ok budget
  have := cut_bound n t d ok budget
  omega

/-- An exact optimum p/q for traffic a/13. Path masses can range over
any ordered additive system. The comparison of rational rates requires
a positive unit whose successive multiples increase strictly. -/
structure ExactRouting (a p q : Nat) : Prop where
  upper : ∀ {W : Type} (L : Amounts W) ps r u, WeightedFeasible L a ps r u →
    L.le (L.copies 7800 r) (L.copies 49725 u)
  scaled : ∀ {W : Type} (L : Amounts W) (v : W), PositiveUnit L v →
    ∀ ps n t, WeightedFeasible L a ps (L.copies n v) (L.copies t v) →
      q*(13*n) ≤ p*(83*t)
  lower : ∀ {W : Type} (L : Amounts W) v, ∃ ps, AtRate L a ps p q (L.copies 192 v)
  common_scale : ∀ {W : Type} (L : Amounts W) (v : W), PositiveUnit L v →
    ∀ x y, (∃ ps, AtRate L a ps x y (L.copies 192 v)) ↔ q*x ≤ p*y
  impossible : ∀ {W : Type} (L : Amounts W) (v : W), PositiveUnit L v →
    ∀ x y, p*y < q*x → ∀ ps, ¬ AtRate L a ps x y v
  matching : RationalRouting a p q
  rational : ∀ x y, RationalRouting a x y ↔ 0 < y ∧ q*x ≤ p*y

theorem exact_routing (ha : a = 1 ∨ a = 12) : ExactRouting a 663 664 where
  upper := weighted_upper ha
  scaled := physical_rate_upper ha
  lower := fun L v => rate_lower ha L v 663 664 (by decide)
  common_scale := rate_iff_on_scale ha
  impossible := above_optimum ha
  matching := (routing_iff ha 663 664).mpr (by decide)
  rational := routing_iff ha

theorem routing_A : ExactRouting 1 663 664 := exact_routing (Or.inl rfl)
theorem routing_B : ExactRouting 12 663 664 := exact_routing (Or.inr rfl)

theorem routing_and_cut_bounds :
    ShortestPrices ∧ ExactRouting 1 663 664 ∧ ExactRouting 12 663 664 ∧
    663*1993 + 1 = 664*1990 ∧ ¬ RationalRouting 1 1990 1993 ∧
    (∀ {W : Type} (L : Amounts W) (v : W), PositiveUnit L v →
      ∀ ps, ¬ AtRate L 1 ps 1990 1993 v) ∧
    CutRateBound single 1 1 1 ∧ CutRateBound chosen 12 663 664 := by
  refine ⟨shortest_prices, routing_A, routing_B, by decide, ?_, no_routing_A, cut_A, cut_B⟩
  rw [routing_A.rational]
  decide

end SixFans

#print axioms SixFans.routing_and_cut_bounds
