import AllPairsLedger

/-! Exact fractional routing and the residual path flow on the same graph.
The edge accounts use traversals in both directions together. -/

namespace ThreeFans.AllPairs
open EdgeSums

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem sum_groups {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun i => ((f i).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem count_rows (mix : Bool) : (routes mix).length = 2444 := by
  suffices ∀ xs : List Nat, (xs.flatMap (group mix)).length =
      (xs.map fun i => (paths i).length).sum by
    exact (this graph.ids).trans path_count
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons,
      group, List.length_map]

theorem route_ok (mix : Bool) (p : Shipment Nat) (hp : p ∈ routes mix) :
    p.valid graph = true ∧ p.tail.length ≤ 4 ∧ p.mass ≤ batch * scale := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨vs, hv, rfl⟩ := List.mem_map.mp h
  obtain ⟨legal, _, len⟩ := (path_facts i hi).2 vs hv
  refine ⟨legal, len, ?_⟩
  change amount mix i vs ≤ _
  unfold amount
  split
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
  · exact Nat.le_trans (Nat.div_le_self _ _) (by decide)

theorem delivery (mix : Bool) (i : Nat) (hi : i ∈ graph.ids) :
    ((routes mix).map fun p => if i = p.k then p.mass else 0).sum = weight mix i := by
  rw [routes, sum_groups]
  calc
    _ = (graph.ids.map fun j => if j = i then weight mix i else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      by_cases hj : j = i
      · subst j
        simp [weight, group, Function.comp_def]
      · simp [group, Function.comp_def, hj, Ne.symm hj]
        exact (sum_whole (paths j) (fun _ => whole.z)).symm.trans (whole.total_empty _)
    _ = _ := by
      have nd : graph.ids.Nodup := List.nodup_range
      rw [Blocks.count_width, nd.count, ite_eq_left hi, Nat.one_mul]

theorem weight_uniform (i : Nat) (hi : i ∈ graph.ids) : weight false i = 2 * scale := by
  have d := (path_facts i hi).1.2.2.2
  have c (xs : List (List Nat)) (m : Nat) :
      (xs.map fun _ => m).sum = xs.length * m := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
  change ((paths i).map fun _ => 2 * scale / (paths i).length).sum = _
  rw [c]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero d)

theorem load_eq (mix : Bool) (e : Edge) (he : e ∈ graph.links) :
    loads graph (routes mix) e = target mix e := by
  have eq : pack graph.links (loads graph (routes mix)) = pack graph.links (target mix) := by
    rw [pack_loads digits _ (fun p hp => (route_ok mix p hp).1), routes, sum_groups]
    calc
      _ = (graph.ids.map (account mix)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro i hi
        simp only [group, List.map_map, Function.comp_def, account, charge, Shipment.trace,
          demand_eq i hi]
      _ = _ := by
        cases mix
        · exact totals.2.2.2.1
        · exact totals.2.2.2.2
  apply unpack _ (targets mix) eq e he
  intro f _
  have h := bounded (G := graph) (routes mix) (batch * scale)
    (fun p hp => by
      rw [Shipment.trace, Plan.hop_length]
      exact (route_ok mix p hp).2) f
  rw [count_rows] at h
  exact Nat.lt_of_le_of_lt h (by decide)

/-- Every shortest path of pair i carries exactly 9240 divided by the
number of shortest paths of i. Hence twice the edge capacity is the sum
of these amounts, i.e. 9240 times ordered edge betweenness. -/
theorem betweenness (e : Edge) (he : e ∈ graph.links) :
    (graph.ids.map fun i => ((paths i).map fun vs =>
      (Network.hops (graph.demand i).src vs).count (edgeKey e) *
        (2 * scale / (paths i).length)).sum).sum = 2 * e.cap := by
  have h := load_eq false e he
  rw [loads, routes, sum_groups] at h
  simpa only [group, List.map_map, Function.comp_def, Shipment.trace, amount, target,
    Bool.false_eq_true, ite_false] using h

theorem routing : whole.feasible graph (routes false) (2 * scale) 2 := by
  refine ⟨fun p hp => (route_ok false p hp).1, ?_, ?_⟩
  · intro i hi
    rw [Amounts.served, sum_whole]
    change 2 * scale ≤ ((routes false).map fun p => if i = p.k then p.mass else 0).sum
    rw [delivery _ i hi, weight_uniform i hi]
    exact Nat.le_refl _
  · intro e he
    rw [used, load_eq false e he, whole_copies, Nat.mul_comm e.cap]
    exact whole.refl _

theorem upper {W : Type} (L : Amounts W) (ps : List (Shipment W)) (r u : W)
    (h : L.feasible graph ps r u) :
    L.le (L.copies 1760 r) (L.copies (1760 * scale) u) :=
  L.routing_bound graph prices ps r u h

theorem optimal (ps : List (Shipment Nat)) (n t : Nat) (h : whole.feasible graph ps n t) :
    n ≤ scale * t := by
  have a := upper whole ps n t h
  rw [whole_copies, whole_copies, Nat.mul_assoc] at a
  exact Nat.le_of_mul_le_mul_left a (by decide)

theorem no_faster {W : Type} (L : Amounts W) (bit : W)
    (positive : ∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit))
    (ps : List (Shipment W)) (n t : Nat) (h : scale * t < n) :
    ¬ L.feasible graph ps (L.copies n bit) (L.copies t bit) := by
  intro hf
  have a := upper L ps _ _ hf
  rw [L.copies_mul, L.copies_mul, Nat.mul_assoc] at a
  exact positive _ (L.trans (L.copies_mono (Nat.mul_lt_mul_of_pos_left h (by decide)) bit) a)

theorem bits (i : Nat) (hi : i ∈ graph.ids) : plan.delivered i = batch * scale := by
  have h := List.all_eq_true.mp totals.2.2.1 i hi
  simp only [deliveryTest, Bool.and_eq_true, decide_eq_true_eq] at h
  change ((routes true).map fun p => if i = p.k then p.mass else 0).sum +
    owner.toList.count i * copies = _
  rw [delivery _ i hi]
  exact h.1

theorem ready : plan.Ready where
  code := Joined.code
  width := by decide +kernel
  ends := by decide +kernel
  subgraph := by decide +kernel
  walks := fun p hp => ⟨(route_ok true p hp).1, (route_ok true p hp).2.1⟩
  budget := by
    intro e he
    have h := of_decide_eq_true (List.all_eq_true.mp capacities e he)
    change loads graph (routes true) e + plan.wires.count (edgeKey e) * copies ≤ frames * e.cap
    rw [load_eq true e he]
    exact h.2

#print axioms betweenness
#print axioms routing
#print axioms optimal
#print axioms ready

end ThreeFans.AllPairs
