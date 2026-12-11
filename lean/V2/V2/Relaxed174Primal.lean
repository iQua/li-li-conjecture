import V2.Bounds

namespace V2
open LiLi.RoutingMetric
open scoped BigOperators

structure ParsedPath (c : Case) (ids : List Nat) (s t : Nat) where
  walk : UWalk (tail c) (head c) s t
  usage : ∀ e : Fin c.edges.size, walk.edgeUsage e = ids.count e.val

private theorem edgeFlag (c : Case) (e g : Fin c.edges.size) :
  (if e = g then 1 else 0 : Nat) = (if (e.val == g.val) = true then 1 else 0) := by
  by_cases h : e = g
  · subst g
    simp
  · have z : e.val ≠ g.val := fun eq => h (Fin.ext eq)
    simp [h, z]

def ParsedPath.forward {c : Case} (e : Fin c.edges.size) {ids : List Nat} {t : Nat}
    (p : ParsedPath c ids (head c e) t) : ParsedPath c (e.val :: ids) (tail c e) t where
  walk := .forward e p.walk
  usage := by
    intro g
    change (if e = g then 1 else 0) + p.walk.edgeUsage g = (e.val :: ids).count g.val
    rw [p.usage, List.count_cons, edgeFlag]
    omega

def ParsedPath.backward {c : Case} (e : Fin c.edges.size) {ids : List Nat} {t : Nat}
    (p : ParsedPath c ids (tail c e) t) : ParsedPath c (e.val :: ids) (head c e) t where
  walk := .backward e p.walk
  usage := by
    intro g
    change (if e = g then 1 else 0) + p.walk.edgeUsage g = (e.val :: ids).count g.val
    rw [p.usage, List.count_cons, edgeFlag]
    omega

def follow (c : Case) : (ids : List Nat) → (s : Nat) → Option (Σ t, ParsedPath c ids s t)
  | [], s => some ⟨s,⟨.nil s,by intro e; rfl⟩⟩
  | k::ks,s =>
    if h : k < c.edges.size then
      let e : Fin c.edges.size := ⟨k,h⟩
      if ht : tail c e = s then
        (follow c ks (head c e)).map fun z => ⟨z.1, ht ▸ z.2.forward e⟩
      else if hh : head c e = s then
        (follow c ks (tail c e)).map fun z => ⟨z.1, hh ▸ z.2.backward e⟩
      else none
    else none

def decodePath (c : Case) (r : Route) :
    Option (ParsedPath c r.path.toList c.demands[r.name]!.src c.demands[r.name]!.dst) :=
  if r.name < c.demands.size then
    (follow c r.path.toList c.demands[r.name]!.src).bind fun z =>
      if h : z.1 = c.demands[r.name]!.dst then some (h ▸ z.2) else none
  else none

abbrev RowsOf (rows : Array Route) (i : Nat) :=
  {j : Fin rows.size // rows[j.val]!.name = i}

private def changeEnds {c : Case} {s t u v : Nat}
    (w : UWalk (tail c) (head c) s t) (hs : s = u) (ht : t = v) :
    UWalk (tail c) (head c) u v := hs ▸ ht ▸ w

private theorem usageChange {c : Case} {s t u v : Nat}
    (w : UWalk (tail c) (head c) s t) (hs : s = u) (ht : t = v)
    (e : Fin c.edges.size) :
    (changeEnds w hs ht).edgeUsage e = w.edgeUsage e := by cases hs; cases ht; rfl

def typedRoute (c : Case) (rows : Array Route)
    (hok : ∀ j : Fin rows.size, (decodePath c rows[j.val]!).isSome = true)
    (i : Fin c.demands.size) (j : RowsOf rows i.val) :
    UWalk (tail c) (head c) c.demands[i.val]!.src c.demands[i.val]!.dst :=
  let p := (decodePath c rows[j.val.val]!).get (hok j.val)
  changeEnds p.walk
    (congrArg (fun k => c.demands[k]!.src) j.property)
    (congrArg (fun k => c.demands[k]!.dst) j.property)

theorem typedUsage (c : Case) (rows : Array Route)
    (hok : ∀ j : Fin rows.size, (decodePath c rows[j.val]!).isSome = true)
    (i : Fin c.demands.size) (j : RowsOf rows i.val) (e : Fin c.edges.size) :
    (typedRoute c rows hok i j).edgeUsage e = rows[j.val.val]!.path.toList.count e.val := by
  unfold typedRoute
  dsimp only
  rw [usageChange]
  exact ((decodePath c rows[j.val.val]!).get (hok j.val)).usage e

structure RoutingFeasible (c : Case) (r : ℝ) where
  P : Fin c.demands.size → Type
  finite : ∀ i, Fintype (P i)
  route : ∀ i, P i → UWalk (tail c) (head c) c.demands[i.val]!.src c.demands[i.val]!.dst
  flow : ∀ i, P i → ℝ
  positive : ∀ i p, 0 ≤ flow i p
  each : ∀ i, letI := finite i; r ≤ ∑ p, flow i p
  shared : ∀ e, letI := finite; (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1

noncomputable def realise (c : Case) (rows : Array Route) (scale each : Nat)
    (hok : ∀ j : Fin rows.size, (decodePath c rows[j.val]!).isSome = true)
    (hs : 0 < scale)
    (hMass : ∀ i : Fin c.demands.size, (∑ j : RowsOf rows i.val, rows[j.val.val]!.amount) = each)
    (hLoad : ∀ e : Fin c.edges.size,
      (∑ i : Fin c.demands.size, ∑ j : RowsOf rows i.val,
        rows[j.val.val]!.amount * rows[j.val.val]!.path.toList.count e.val) ≤ scale) :
    RoutingFeasible c ((each:ℝ)/scale) where
  P := fun i => RowsOf rows i.val
  finite := fun _ => inferInstance
  route := typedRoute c rows hok
  flow := fun _ j => (rows[j.val.val]!.amount : ℝ) / scale
  positive := by intros; positivity
  each := by
    intro i
    rw [← Finset.sum_div, ← Nat.cast_sum, hMass i]
  shared := by
    intro e
    simp_rw [typedUsage, div_mul_eq_mul_div, ← Finset.sum_div]
    apply (div_le_one (by positivity : 0 < (scale:ℝ))).mpr
    exact_mod_cast hLoad e

namespace Relaxed174
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ourScale : Nat := 6218453504183294391664
def ourEach : Nat := 6208158051361798871148

theorem allTyped :
    ∀ j : Fin packing.size, (decodePath witness packing[j.val]!).isSome = true := by native_decide

theorem massVerified :
    ∀ i : Fin witness.demands.size,
      (∑ j : RowsOf packing i.val, packing[j.val.val]!.amount) = ourEach := by native_decide

theorem loadsVerified :
    ∀ e : Fin witness.edges.size,
      (∑ i : Fin witness.demands.size, ∑ j : RowsOf packing i.val,
        packing[j.val.val]!.amount * packing[j.val.val]!.path.toList.count e.val) ≤ ourScale := by
  native_decide

noncomputable def realLower : RoutingFeasible witness ((603 : ℝ) / 604) := by
  have hp : ((ourEach : ℝ) / (ourScale : ℝ)) = (603 : ℝ) / 604 := by
    norm_num [ourEach,ourScale]
  rw [← hp]
  exact realise witness packing ourScale ourEach allTyped (by decide) massVerified loadsVerified

theorem exactFractionalOptimum :
    IsGreatest {r : ℝ | Nonempty (RoutingFeasible witness r)} ((603 : ℝ) / 604) := by
  refine ⟨⟨realLower⟩, ?_⟩
  intro r hr
  rcases hr with ⟨f⟩
  letI := f.finite
  exact relaxed174_routing_upper f.P f.route f.flow r f.positive f.each f.shared

#print axioms allTyped
#print axioms massVerified
#print axioms loadsVerified
#print axioms exactFractionalOptimum
end Relaxed174
end V2
