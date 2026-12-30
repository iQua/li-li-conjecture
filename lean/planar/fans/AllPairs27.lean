import AllPairsRouting
import HybridLinear
import FlowScale

/-!
A planar bipartite network with all 702 ordered pairs active. Edge
capacities are 4620 times ordered edge betweenness. Rates below are
normalized by the same factor. The fractional routing optimum is one.
The binary linear codes approach 73548/73547 from below, with a strict
finite separation already at 220642 batches.
-/

namespace ThreeFans.AllPairs

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem pair_nodup : pairs.Nodup := by
  rw [← shape.2.2.2.1]
  change (requests.toList.map fun d => (d.src,d.dst)).Nodup
  rw [requests, List.toList_toArray, List.map_map]
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.nodup_range (n := 702))
  intro i j hij he
  simp only [Function.comp_def, spec, Prod.mk.injEq] at he
  apply hij
  split at he <;> split at he <;> omega

theorem shortest (i : Nat) (hi : i ∈ graph.ids) :
    (∀ vs, graph.legal i vs = true → graph.price i ≤ vs.length) ∧
    (∃ vs, graph.legal i vs = true ∧ vs.length = graph.price i) := by
  constructor
  · intro vs hv
    have h := (graph.distance prices i vs hv).2.2
    rwa [Plan.hop_length] at h
  · obtain ⟨vs, h⟩ := List.exists_mem_of_length_pos (path_facts i hi).1.2.1
    exact ⟨vs, (shortest_iff i hi vs).mp h⟩

/-- Clearing a common denominator for path volumes. -/
def Routable (p q : Nat) : Prop :=
  0 < q ∧ ∃ d : Nat, 0 < d ∧ ∃ ps,
    whole.feasible graph ps (scale * p * d) (q * d)

theorem routing_iff (p q : Nat) : Routable p q ↔ 0 < q ∧ p ≤ q := by
  constructor
  · rintro ⟨hq, d, hd, ps, h⟩
    have a := optimal ps _ _ h
    rw [← Nat.mul_assoc scale q d] at a
    exact ⟨hq, Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right a hd) (by decide)⟩
  · rintro ⟨hq, hp⟩
    have f := rescale_flow routing whole q
    rw [whole_copies, whole_copies, Nat.mul_comm 2 q] at f
    refine ⟨hq, 2, by decide, _, f.1, ?_, f.2.2⟩
    intro i hi
    apply Nat.le_trans _ (f.2.1 i hi)
    rw [Nat.mul_comm _ 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hp)

theorem protocol (n : Nat) :
    Binary graph (fun _ => n * (batch * scale)) ((n+3) * frames) := by
  apply Plan.realizes ready n _ _ _ rfl
  intro i hi
  exact congrArg (n * ·) (bits i (List.mem_range.mpr hi))

/-- A rate certificate in terms of integers only. For every rational
p/q below 73548/73547 there is a finite block with rate above p/q. -/
theorem approach (p q : Nat) (h : p * 73547 < q * 73548) :
    ∃ k t : Nat, 0 < t ∧ p * (scale * t) < q * k ∧ Binary graph (fun _ => k) t := by
  obtain ⟨n, _, hn⟩ := amortize h
  refine ⟨n * (batch * scale), (n+3) * frames, Nat.mul_pos (by omega) (by decide),
    ?_, protocol n⟩
  change p * (scale * ((n+3) * 73547)) < q * (n * (73548 * scale))
  rw [Nat.mul_left_comm p, Nat.mul_comm 73548 scale, Nat.mul_left_comm n scale,
    Nat.mul_left_comm q scale]
  exact Nat.mul_lt_mul_of_pos_left hn (by decide)

def blockBits := launches * (batch * scale)
def rounds := (launches + 3) * frames

theorem margin : blockBits = scale * rounds + scale ∧ 0 < rounds := by decide

theorem impossible {W : Type} (L : Amounts W) (v : W)
    (pos : ∀ k, ¬ L.le (L.copies (k+1) v) (L.copies k v)) (ps : List (Shipment W)) :
    ¬ L.feasible graph ps (L.copies blockBits v) (L.copies rounds v) :=
  no_faster L v pos ps _ _ (by decide)

structure AllPairsSeparation : Prop where
  size : graph.sites = 27 ∧ graph.links.length = 50 ∧ graph.inputs = 702
  plane : DrawingChecks graph
  bipartite : (graph.links.all fun e =>
    (graph.level 0 e.u % 2) != (graph.level 0 e.v % 2)) = true
  demands : graph.demands.size = graph.inputs ∧
    graph.demands.toList.map (fun d => (d.src,d.dst)) = pairs ∧ pairs.Nodup ∧
    ∀ s t, (s,t) ∈ pairs ↔ s < 27 ∧ t < 27 ∧ s ≠ t
  distances : graph.PriceChecks
  geodesics : ∀ i ∈ graph.ids, (paths i).Nodup ∧ 0 < (paths i).length ∧
    ∀ vs, vs ∈ paths i ↔ graph.legal i vs = true ∧ vs.length = graph.price i
  capacities : ∀ e ∈ graph.links,
    (graph.ids.map fun i => ((paths i).map fun vs =>
      (Network.hops (graph.demand i).src vs).count (edgeKey e) *
        (2 * scale / (paths i).length)).sum).sum = 2 * e.cap
  exactRate : ∀ p q, Routable p q ↔ 0 < q ∧ p ≤ q
  attainment : ∀ {W : Type} (L : Amounts W) v, ∃ ps,
    L.feasible graph ps (L.copies (2 * scale) v) (L.copies 2 v)
  finite : Binary graph (fun _ => blockBits) rounds
  strict : scale * rounds < blockBits
  obstruction : ∀ {W : Type} (L : Amounts W) (v : W),
    (∀ k, ¬ L.le (L.copies (k+1) v) (L.copies k v)) →
    ∀ ps, ¬ L.feasible graph ps (L.copies blockBits v) (L.copies rounds v)
  lower : ∀ p q : Nat, p * 73547 < q * 73548 →
    ∃ k t : Nat, 0 < t ∧ p * (scale * t) < q * k ∧ Binary graph (fun _ => k) t

theorem all_pairs_separation : AllPairsSeparation where
  size := ⟨rfl, shape.2.1, rfl⟩
  plane := drawing
  bipartite := shape.2.2.2.2
  demands := ⟨shape.2.2.1, shape.2.2.2.1, pair_nodup, all_pairs⟩
  distances := prices
  geodesics := fun i hi => ⟨(path_facts i hi).1.1, (path_facts i hi).1.2.1, shortest_iff i hi⟩
  capacities := betweenness
  exactRate := routing_iff
  attainment := fun L v => ⟨_, rescale_flow routing L v⟩
  finite := protocol launches
  strict := by decide
  obstruction := impossible
  lower := approach

#print axioms all_pairs_separation

end ThreeFans.AllPairs
