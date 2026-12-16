import UnitBase

/-!
The potentials bound the length of every walk, with no restriction
on repeated edges or vertices.
-/

namespace ThreeFansUnit

abbrev Port := Nat × Nat

namespace Network
variable (G : Network)

def ids := List.range G.inputs
def keyList := G.links.map edgeKey
def paid (k : Port) : Bool := decide (k.1 < G.leafStart ∧ k.2 < G.leafStart)
def paidKeys := G.keyList.filter G.paid
def weight (k : Port) := if G.paid k then 1 else 0
def demand (i : Nat) := G.demands.getD i default
def price (i : Nat) := (G.demand i).price
def level (s v : Nat) := G.potentials s v

def stepTest (s : Nat) (k : Port) : Bool :=
  decide (G.level s k.1 ≤ G.level s k.2 + G.weight k ∧ G.level s k.2 ≤ G.level s k.1 + G.weight k)

def endpointTest (i : Nat) : Bool :=
  let d := G.demand i
  decide (d.src < G.sites ∧ d.dst < G.sites ∧ G.level d.src d.src = 0 ∧
    G.level d.src d.dst = G.price i)

structure PriceChecks : Prop where
  steps : ((List.range G.sites).all fun s => G.keyList.all (G.stepTest s)) = true
  ends : G.ids.all G.endpointTest = true
  request : (G.ids.map G.price).sum = G.cost
  paidCount : G.paidKeys.length = G.paidSlots
  unit : G.links.all (fun e => decide (e.cap = 1)) = true
  simple : G.keyList.Nodup

def hops (u : Nat) : List Nat → List Port
  | [] => []
  | v :: vs => port u v :: hops v vs

def paidHops (u : Nat) (vs : List Nat) := (hops u vs).filter G.paid

def lastSite (u : Nat) : List Nat → Nat
  | [] => u
  | v :: vs => lastSite v vs

/-- The list omits only the starting vertex of a walk. -/
def legal (i : Nat) (vs : List Nat) : Bool :=
  decide (i < G.inputs ∧ lastSite (G.demand i).src vs = (G.demand i).dst) &&
    (hops (G.demand i).src vs).all fun k => decide (k ∈ G.keyList)

variable (hP : PriceChecks G)

include hP

theorem step_bound (s u v : Nat) (hs : s < G.sites) (hk : port u v ∈ G.keyList) :
    G.level s v ≤ G.level s u + G.weight (port u v) := by
  have a := List.all_eq_true.mp hP.steps s (List.mem_range.mpr hs)
  have b := List.all_eq_true.mp a (port u v) hk
  simp only [stepTest, decide_eq_true_eq] at b
  by_cases h : u ≤ v
  · simpa [port, h] using b.2
  · have h' : v ≤ u := by omega
    simpa [port, h'] using b.1

theorem walk_bound (s u : Nat) (vs : List Nat) (hs : s < G.sites)
    (h : ∀ k ∈ hops u vs, k ∈ G.keyList) :
    G.level s (lastSite u vs) ≤ G.level s u + (G.paidHops u vs).length := by
  induction vs generalizing u with
  | nil => simp [paidHops, hops, lastSite]
  | cons v vs ih =>
    have a := step_bound G hP s u v hs (h _ (by simp [hops]))
    have b := ih v (by intro k hk; exact h k (by simp [hops, hk]))
    by_cases hp : G.paid (port u v) = true
    · simp [paidHops, hops, lastSite, hp]
      simp [weight, hp] at a
      unfold paidHops at b
      omega
    · simp [paidHops, hops, lastSite, hp]
      simp [weight, hp] at a
      unfold paidHops at b
      omega

theorem distance (i : Nat) (vs : List Nat) (h : G.legal i vs = true) :
    i ∈ G.ids ∧ (∀ k ∈ hops (G.demand i).src vs, k ∈ G.keyList) ∧
    G.price i ≤ (G.paidHops (G.demand i).src vs).length := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hi : i ∈ G.ids := List.mem_range.mpr h.1.1
  have x := List.all_eq_true.mp hP.ends i hi
  simp only [endpointTest, decide_eq_true_eq] at x
  refine ⟨hi, h.2, ?_⟩
  have a := walk_bound G hP (G.demand i).src (G.demand i).src vs x.1 h.2
  rw [h.1.2, x.2.2.1, x.2.2.2, Nat.zero_add] at a
  exact a

end Network
end ThreeFansUnit
