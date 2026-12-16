import ComponentRestriction

namespace WidthTwoV2.DisconnectedConverse

open SimpleGraph
open WidthTwoV2.CausalTape WidthTwoV2.TensorBudget WidthTwoV2.ScalarExtension
open WidthTwoV2.CodedToRouting WidthTwoV2.Components WidthTwoV2.ComponentRestriction
open FractionalRouting.GraphMetric
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {F : Type*} {V I : Type} [Field F] {G : SimpleGraph V}
variable [DecidableEq I] [DecidableEq V] [Fintype I]
variable [Fintype V] [Fintype (Link G)]

def localToll (c : G.ConnectedComponent) (w : Link G→Nat) :
    Link c.toSimpleGraph→Nat := w ∘ c.toSimpleGraph_hom.mapEdgeSet

theorem toll_subSend (c : G.ConnectedComponent) (w : Link G→Nat)
    (s : PhysicalSend G I F) (h : s.dart.fst ∈ c) :
    localToll c w (linkOf (subSend c s h).dart) = w (linkOf s.dart) := rfl

theorem cost_inclusion (c : G.ConnectedComponent) (w : Link G→Nat)
    {a b : c} (p : c.toSimpleGraph.Walk a b) :
    WalkCost (localToll c w) p = WalkCost w (p.map c.toSimpleGraph_hom) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [Walk.map,cost_cons,ih]
    rfl

theorem distance_inclusion (c : G.ConnectedComponent) (w : Link G→Nat) (a b : c) :
    distance G w a.val b.val ≤ distance c.toSimpleGraph (localToll c w) a b := by
  obtain ⟨p,hp⟩ := shortest_walk (localToll c w) (c.connected_toSimpleGraph a b)
  rw [← hp,cost_inclusion c w]
  exact distance_le_walk w _

def localLedger (c : G.ConnectedComponent) (w : Link G→Nat)
    (steps : List (PhysicalSend G I F)) :=
  ((wireLedger (restrictSteps c steps)).map (localToll c w)).sum

theorem localLedger_cons (c : G.ConnectedComponent) (w : Link G→Nat)
    (s : PhysicalSend G I F) (ss : List (PhysicalSend G I F)) :
    localLedger c w (s::ss) =
      (if G.connectedComponentMk s.dart.fst=c then w (linkOf s.dart) else 0) +
      localLedger c w ss := by
  unfold localLedger restrictSteps
  rw [List.filterMap_cons]
  by_cases h : s.dart.fst ∈ c
  · have h' : G.connectedComponentMk s.dart.fst=c := h
    simp [filterOp,h,h',wireLedger,toll_subSend]
  · have h' : G.connectedComponentMk s.dart.fst≠c := h
    simp [filterOp,h,h']

local instance finiteComponents : Fintype G.ConnectedComponent := Fintype.ofFinite _

theorem ledger_partition (w : Link G→Nat) (steps : List (PhysicalSend G I F)) :
    (∑ c : G.ConnectedComponent, localLedger c w steps) = ((wireLedger steps).map w).sum := by
  induction steps with
  | nil => simp [localLedger,restrictSteps,wireLedger]
  | cons s ss ih =>
    simp only [localLedger_cons,Finset.sum_add_distrib,ih,wireLedger,List.map_cons,List.sum_cons]
    congr 1
    exact Finset.sum_eq_single (G.connectedComponentMk s.dart.fst) (by
      intro y _ hn
      simp [Ne.symm hn]) (by simp) |>.trans (by simp)

theorem priced_local_subrun (c : G.ConnectedComponent) (emb : Embeddings F c.toSimpleGraph)
    (w : Link G→Nat) (src dst : I→V) (steps : List (PhysicalSend G I F))
    (z : Local F V I) (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i, row (K:=F) i ∈ z (dst i)) :
    (∑ i, distance c.toSimpleGraph (localToll c w) (place c (src i)) (place c (dst i))) ≤
      localLedger c w steps := by
  let : Fintype (Link c.toSimpleGraph) := Fintype.ofFinite _
  obtain ⟨out,hout,hw⟩ := local_execution c src dst steps z run decode
  have h := priced_physical_execution c.connected_toSimpleGraph emb (place c ∘ src) (place c ∘ dst)
    (restrictSteps c steps) out hout hw (localToll c w)
  rw [sum_visits_price] at h
  exact h

private theorem demand_partition_le (w : Link G→Nat) (src dst : I→V)
    (h : ∀ i, G.Reachable (src i) (dst i)) :
    (∑ i, distance G w (src i) (dst i)) ≤
      ∑ c : G.ConnectedComponent, ∑ i,
        distance c.toSimpleGraph (localToll c w) (place c (src i)) (place c (dst i)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  let c := G.connectedComponentMk (src i)
  have hs : src i ∈ c := rfl
  have hd : dst i ∈ c := (ConnectedComponent.sound (h i)).symm
  have hc : distance G w (src i) (dst i) ≤
      distance c.toSimpleGraph (localToll c w) (place c (src i)) (place c (dst i)) := by
    rw [place_in c _ hs,place_in c _ hd]
    exact distance_inclusion (G:=G) c w ⟨src i,hs⟩ ⟨dst i,hd⟩
  exact hc.trans (Finset.single_le_sum
    (f := fun t : G.ConnectedComponent =>
      distance t.toSimpleGraph (localToll t w) (place t (src i)) (place t (dst i)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))

theorem priced_disconnected (emb : ∀ c : G.ConnectedComponent, Embeddings F c.toSimpleGraph)
    (w : Link G→Nat) (src dst : I→V) (steps : List (PhysicalSend G I F))
    (z : Local F V I) (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i, row (K:=F) i ∈ z (dst i)) :
    (∑ i, distance G w (src i) (dst i)) ≤ ∑ e, w e * visits e (wireLedger steps) := by
  rw [sum_visits_price, ← ledger_partition w steps]
  have reach := decoded_demands_reachable src dst steps z run decode
  apply (demand_partition_le w src dst reach).trans
  exact Finset.sum_le_sum fun c _ => priced_local_subrun c (emb c) w src dst steps z run decode

/-- This shortest-path argument requires only reachability of the actual
demands, not connectivity of transit vertices. -/
theorem fractional_routes_for_reachable (src dst : I→V) (reach : ∀ i, G.Reachable (src i) (dst i))
    (cap : Link G→Nat)
    (hcost : ∀ w : Link G→Nat, (∑ i, distance G w (src i) (dst i)) ≤ ∑ e, w e * cap e) :
    ∃ (B : Type) (_ : Fintype B) (p : B→ℝ) (routes : B→RouteAssignment G src dst),
      (∀ b, 0≤p b) ∧ ∑ b,p b=1 ∧
      ∀ e, ∑ b,p b * (routeLoad src dst (routes b) e : ℝ) ≤ (cap e : ℝ) := by
  have h : ∀ w : Link G → Nat, ∃ r : RouteAssignment G src dst,
      ∑ e, w e * routeLoad src dst r e ≤ ∑ e, w e * cap e := by
    intro w
    choose r mine using (fun i : I => shortest_path w (reach i))
    refine ⟨r,?_⟩
    rw [toll_on_route_load]
    simpa only [mine] using hcost w
  exact FractionalRouting.exists_fractional_mixture_of_nat (routeLoad src dst) cap h

/-- End-to-end coding-to-routing adapter on every finite (possibly
disconnected) graph, given the width-two metric embedding on each component. -/
theorem route_disconnected (emb : ∀ c : G.ConnectedComponent, Embeddings F c.toSimpleGraph)
    (src dst : I→V) (steps : List (PhysicalSend G I F)) (z : Local F V I)
    (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i (x y : I→F),
      (∀ a ∈ z (dst i), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) → x i=y i)
    (cap : Link G→Nat) (budget : ∀ e, visits e (wireLedger steps) ≤ cap e) :
    ∃ (B : Type) (_ : Fintype B) (p : B→ℝ) (routes : B→RouteAssignment G src dst),
      (∀ b, 0≤p b) ∧ ∑ b,p b=1 ∧
      ∀ e, ∑ b,p b * (routeLoad src dst (routes b) e : ℝ) ≤ (cap e : ℝ) := by
  have hd := decoded_rows dst decode
  apply fractional_routes_for_reachable src dst (decoded_demands_reachable src dst steps z run hd) cap
  intro w
  refine (priced_disconnected emb w src dst steps z run hd).trans ?_
  exact Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left (w e) (budget e)

#print axioms priced_disconnected
#print axioms route_disconnected

end
end WidthTwoV2.DisconnectedConverse

