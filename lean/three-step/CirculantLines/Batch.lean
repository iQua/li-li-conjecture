import CirculantLines.Network

namespace CirculantLines

/-- A finite collection of walks with integer multiplicities. -/
inductive Batch (m : ℤ) : Charge → Prop
  | zero : Batch m (fun _ => 0)
  | trip {i d : ℤ} {W : Charge} (hd : good m d) (hi : i ∈ ix m) (hw : 3*m ≤ i+d)
      (w : Walk m (i+d-3*m) i W) : Batch m (fun p => p d i + W p)
  | join {U V : Charge} (u : Batch m U) (v : Batch m V) :
      Batch m (fun p => U p + V p)
  | scale {U : Charge} (u : Batch m U) {a : ℤ} (ha : 0 ≤ a) :
      Batch m (fun p => (a:ℝ)*U p)

theorem Batch.routing {m : ℤ} {U : Charge} (h : Batch m U) : Routing m U := by
  induction h with
  | zero => exact Routing.zero
  | trip hd hi hw w => exact Routing.trip hd hi hw w
  | join _ _ ih jh => exact ih.join jh
  | scale _ ha ih => exact ih.scale (by exact_mod_cast ha)

theorem Batch.total {m : ℤ} {α : Type} {s : Finset α} {f : α → Charge}
    (h : ∀ i ∈ s, Batch m (f i)) : Batch m (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Batch.zero (m := m))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).join
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A single demand and a single walk joining its endpoints. -/
inductive Trip (m : ℤ) : Charge → Prop
  | mk {i d : ℤ} {W : Charge} (hd : good m d) (hi : i ∈ ix m) (hw : 3*m ≤ i+d)
      (w : Walk m (i+d-3*m) i W) : Trip m (fun p => p d i + W p)

theorem Trip.batch {m : ℤ} {U : Charge} (t : Trip m U) : Batch m U := by
  cases t with
  | mk hd hi hw w => exact .trip hd hi hw w

theorem Trip.routing {m : ℤ} {U : Charge} (t : Trip m U) : Routing m U :=
  t.batch.routing

/-- A sum of k walks with nonnegative integer multiplicities.
Repeated walks may be combined, so k bounds the support. -/
inductive WalkCount (m : ℤ) : Charge → ℤ → Prop
  | zero : WalkCount m (fun _ => 0) 0
  | weight {U : Charge} {a : ℤ} (t : Trip m U) (ha : 0 ≤ a) :
      WalkCount m (fun p => (a:ℝ)*U p) 1
  | join {U V : Charge} {b c : ℤ} (u : WalkCount m U b) (v : WalkCount m V c) :
      WalkCount m (fun p => U p + V p) (b+c)

theorem WalkCount.batch {m k : ℤ} {U : Charge} (h : WalkCount m U k) : Batch m U := by
  induction h with
  | zero => exact .zero
  | weight t ha => exact t.batch.scale ha
  | join _ _ ih ig => exact ih.join ig

/-- Integer multiplicities attaining the fractional optimum at capacity C. -/
def WholeOptimal (m C : ℤ) : Prop :=
  ∃ U, Batch m U ∧ ∀ d, good m d → ∀ i ∈ ix m,
    if i+d < 3*m then U (probe d i) ≤ (C:ℝ)
    else (C:ℝ) * P m / S m ≤ U (probe d i)

end CirculantLines
