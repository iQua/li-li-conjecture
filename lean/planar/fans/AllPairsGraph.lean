import Joined

/-!
Every ordered pair of distinct vertices of the joined three-fan graph
has its own demand. One unit of rate is 4620 bits per pair per round.
The capacities below are verified against the equal split over all
shortest paths. Each capacity is shared between the two directions.
-/

namespace ThreeFans.AllPairs

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

def scale : Nat := 4620
def batch : Nat := 73548
def copies : Nat := 6129 * scale
def frames : Nat := batch - 1
def launches : Nat := 220642

def pairs : List (Nat × Nat) :=
  (List.range 27).flatMap fun u =>
    ((List.range 27).filter (· != u)).map fun v => (u,v)

def scaledLinks : List Edge := [
  ⟨0,1,301124⟩,
  ⟨7,1,205253⟩,
  ⟨8,1,204049⟩,
  ⟨9,1,204677⟩,
  ⟨7,2,76417⟩,
  ⟨7,4,96144⟩,
  ⟨8,4,95294⟩,
  ⟨8,6,78171⟩,
  ⟨9,2,87329⟩,
  ⟨17,6,92511⟩,
  ⟨3,2,121594⟩,
  ⟨3,4,136994⟩,
  ⟨5,4,133890⟩,
  ⟨5,6,123950⟩,
  ⟨0,2,292952⟩,
  ⟨0,4,338666⟩,
  ⟨0,6,268068⟩,
  ⟨15,1,204592⟩,
  ⟨16,1,204592⟩,
  ⟨17,1,194499⟩,
  ⟨15,10,78248⟩,
  ⟨15,12,95760⟩,
  ⟨16,12,95760⟩,
  ⟨16,14,78248⟩,
  ⟨17,10,92588⟩,
  ⟨25,14,92588⟩,
  ⟨11,10,124104⟩,
  ⟨11,12,133736⟩,
  ⟨13,12,133736⟩,
  ⟨13,14,124104⟩,
  ⟨0,10,268068⟩,
  ⟨0,12,334968⟩,
  ⟨0,14,268068⟩,
  ⟨23,1,204049⟩,
  ⟨24,1,205253⟩,
  ⟨25,1,194499⟩,
  ⟨26,1,204677⟩,
  ⟨23,18,78171⟩,
  ⟨23,20,95294⟩,
  ⟨24,20,96144⟩,
  ⟨24,22,76417⟩,
  ⟨25,18,92511⟩,
  ⟨26,22,87329⟩,
  ⟨19,18,123950⟩,
  ⟨19,20,133890⟩,
  ⟨21,20,136994⟩,
  ⟨21,22,121594⟩,
  ⟨0,18,268068⟩,
  ⟨0,20,338666⟩,
  ⟨0,22,292952⟩]

def spec (i : Nat) : Demand :=
  let u := i / 26
  let j := i % 26
  let v := if j < u then j else j+1
  ⟨u, v, Joined.data.level u v⟩

def requests : Array Demand := ((List.range 702).map spec).toArray

def graph : Network where
  sites := 27
  inputs := 702
  slots := 1760 * scale
  cost := 1760
  batches := launches
  links := scaledLinks
  demands := requests
  coords := Joined.coords
  potentials := Joined.potentials
  program := #[]
  matching := []

/-- The copy of each coded input belongs to this all-pairs demand. -/
def owner : Array Nat := #[192,218,244,194,220,455,200,226,252,202,228,462,188,210,238,446,94,138,92,145,393,419,445,395,421,655,408,434,460,410,436,671,404,426,454,662,310,354,308,361,601,627,653,603,629,681,609,635,661,611,637,689,620,642,670,696,519,570,501,554]

def neighbors : Array (List Nat) := #[
  [1,2,4,6,10,12,14,18,20,22],
  [0,7,8,9,15,16,17,23,24,25,26],
  [0,3,7,9],
  [2,4],
  [0,3,5,7,8],
  [4,6],
  [0,5,8,17],
  [1,2,4],
  [1,4,6],
  [1,2],
  [0,11,15,17],
  [10,12],
  [0,11,13,15,16],
  [12,14],
  [0,13,16,25],
  [1,10,12],
  [1,12,14],
  [1,6,10],
  [0,19,23,25],
  [18,20],
  [0,19,21,23,24],
  [20,22],
  [0,21,24,26],
  [1,18,20],
  [1,20,22],
  [1,14,18],
  [1,22]]

theorem shape :
    graph.keyList = Joined.data.keyList ∧ graph.links.length = 50 ∧
    graph.demands.size = 702 ∧ graph.demands.toList.map (fun d => (d.src, d.dst)) = pairs ∧
    (graph.links.all fun e => (graph.level 0 e.u % 2) != (graph.level 0 e.v % 2)) = true := by
  decide +kernel

theorem all_pairs (s t : Nat) :
    (s,t) ∈ pairs ↔ s < 27 ∧ t < 27 ∧ s ≠ t := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    bne_iff_ne, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hn⟩, rfl, rfl⟩
    exact ⟨hu, hv, Ne.symm hn⟩
  · rintro ⟨hs, ht, hn⟩
    exact ⟨s, hs, t, ⟨ht, Ne.symm hn⟩, rfl, rfl⟩

theorem demand_eq (i : Nat) (hi : i ∈ graph.ids) : graph.demand i = spec i := by
  have h : i < 702 := List.mem_range.mp hi
  change requests.getD i default = _
  simp [requests, Array.getD, h]

theorem drawing : DrawingChecks graph := by constructor <;> decide +kernel

theorem ends_ok :
    (graph.ids.all fun i =>
      let d := spec i
      decide (d.src < graph.sites ∧ d.dst < graph.sites ∧ graph.level d.src d.src = 0 ∧
        graph.level d.src d.dst = d.price ∧ graph.level d.dst d.src = d.price ∧
        graph.level d.dst d.dst = 0 ∧ d.price ≤ 4)) = true := by
  decide +kernel

theorem prices : graph.PriceChecks where
  steps := by decide +kernel
  ends := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨a, b, c, d, _⟩ := of_decide_eq_true (List.all_eq_true.mp ends_ok i hi)
    simp only [Network.endpointTest, Network.price, demand_eq i hi, decide_eq_true_eq]
    exact ⟨a, b, c, d⟩
  request := by
    have e : graph.ids.map graph.price = graph.ids.map fun i => (spec i).price :=
      List.map_congr_left fun i hi => congrArg Demand.price (demand_eq i hi)
    rw [e]
    decide +kernel
  capacity := by decide +kernel
  simple := by decide +kernel

theorem neighbor_edges :
    ((List.range 27).all fun u => (neighbors.getD u []).all fun v =>
      decide (v < 27 ∧ port u v ∈ graph.keyList)) = true := by decide +kernel

theorem adjacency :
    (graph.keyList.all fun k => decide
      (k.1 ∈ neighbors.getD k.2 [] ∧ k.2 ∈ neighbors.getD k.1 [])) = true := by
  decide +kernel

#print axioms prices
#print axioms drawing

end ThreeFans.AllPairs
