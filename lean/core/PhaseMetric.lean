import RoutingMetric

/-!
# From local physical edge tags to the concrete routing metric

This bridge constructs zero/one-hop physical gate walks from actual endpoint
equalities, rather than asking for an assumed route projection. It also counts
marked gates by their layer and physical-edge identity. The tagged compiler
must supply the displayed local, chronological and disjointness properties.
-/

namespace LiLi.PhaseMetric

open scoped BigOperators
open LiLi.WireNetwork LiLi.RoutingMetric

variable {N M L : ℕ} {V E : Type*}

structure PhysicalTags (C : Circuit N M) (tail head : E → V) (host : Fin N → V) where
  edge : Fin M → Option E
  local_hosts : ∀ g, edge g = none → host (C.control g) = host (C.target g)
  cross_hosts : ∀ g e, edge g = some e →
    (host (C.control g) = tail e ∧ host (C.target g) = head e) ∨
    (host (C.control g) = head e ∧ host (C.target g) = tail e)

namespace PhysicalTags

variable {C : Circuit N M} {tail head : E → V} {host : Fin N → V}
variable (D : PhysicalTags C tail head host)

def cutFlag (F : Finset E) [DecidableEq E] (e : E) : ℕ := if e ∈ F then 1 else 0

noncomputable def selected (F : Finset E) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun g => ∃ e, D.edge g = some e ∧ e ∈ F

@[simp] theorem mem_selected (F : Finset E) (g : Fin M) :
    g ∈ D.selected F ↔ ∃ e, D.edge g = some e ∧ e ∈ F := by
  classical
  simp [selected]

theorem gatePath_exists (cut : E → ℕ) (g : Fin M) :
    ∃ p : UWalk tail head (host (C.control g)) (host (C.target g)),
      p.hops = (D.edge g).elim 0 (fun _ => 1) ∧
      p.marks cut = (D.edge g).elim 0 cut := by
  cases he : D.edge g with
  | none =>
    have hh := D.local_hosts g he
    rw [hh]
    exact ⟨.nil _, rfl, rfl⟩
  | some e =>
    rcases D.cross_hosts g e he with ⟨hc, ht⟩ | ⟨hc, ht⟩
    · rw [hc,ht]
      exact ⟨.forward e (.nil _), rfl, by simp [UWalk.marks]⟩
    · rw [hc,ht]
      exact ⟨.backward e (.nil _), rfl, by simp [UWalk.marks]⟩

noncomputable def gatePath (cut : E → ℕ) (g : Fin M) :
    UWalk tail head (host (C.control g)) (host (C.target g)) :=
  Classical.choose (D.gatePath_exists cut g)

theorem gatePath_hops (cut : E → ℕ) (g : Fin M) :
    (D.gatePath cut g).hops = (D.edge g).elim 0 (fun _ => 1) :=
  (Classical.choose_spec (D.gatePath_exists cut g)).1

theorem gatePath_marks (cut : E → ℕ) (g : Fin M) :
    (D.gatePath cut g).marks cut = (D.edge g).elim 0 cut :=
  (Classical.choose_spec (D.gatePath_exists cut g)).2

theorem gatePath_hops_le_one (cut : E → ℕ) (g : Fin M) :
    (D.gatePath cut g).hops ≤ 1 := by
  rw [D.gatePath_hops]
  cases D.edge g <;> simp

theorem gatePath_cut_marks [DecidableEq E] (F : Finset E) (g : Fin M) :
    (D.gatePath (cutFlag F) g).marks (cutFlag F) =
      if g ∈ D.selected F then 1 else 0 := by
  rw [D.gatePath_marks]
  cases he : D.edge g <;> simp [he, mem_selected, cutFlag]

end PhysicalTags

/-- Exactly the metadata a chronological list of local phases and disjoint
cross layers supplies. Phase labels are numerical witnesses, not path bounds. -/
structure LayerTags (C : Circuit N M) (tail head : E → V) (host : Fin N → V) (L : ℕ)
    extends PhysicalTags C tail head host where
  phase : Fin M → ℕ
  phase_mono : Monotone phase
  phase_bound : ∀ g, phase g ≤ 2 * L
  cross_odd : ∀ g e, edge g = some e → phase g % 2 = 1
  disjoint : ∀ g g', g ≠ g' → phase g = phase g' → phase g % 2 = 1 →
    ∀ r, ¬ ((C.control g = r ∨ C.target g = r) ∧
      (C.control g' = r ∨ C.target g' = r))
  edge_unique : ∀ g g' e, phase g = phase g' → edge g = some e → edge g' = some e → g = g'

namespace LayerTags

variable {C : Circuit N M} {tail head : E → V} {host : Fin N → V}
variable (D : LayerTags C tail head host L)

noncomputable def realization [DecidableEq E] (F : Finset E) :
    LayeredPhysicalRealization C (pt := tail) (ph := head) host (PhysicalTags.cutFlag F)
      (D.toPhysicalTags.selected F) L where
  gatePath := D.toPhysicalTags.gatePath (PhysicalTags.cutFlag F)
  gate_mark := D.toPhysicalTags.gatePath_cut_marks F
  phase := D.phase
  phase_mono := D.phase_mono
  phase_bound := D.phase_bound
  gate_hops := D.toPhysicalTags.gatePath_hops_le_one _
  cross_odd := by
    intro g hg
    rw [D.toPhysicalTags.gatePath_hops] at hg
    cases he : D.edge g with
    | none => simp [he] at hg
    | some e => exact D.cross_odd g e he
  disjoint := D.disjoint

end LayerTags

/-- Generic finite cardinality budget, retaining physical edge identities. -/
theorem marked_gate_count_le {G E : Type*} [Fintype G]
    (selected : Finset G) (F : Finset E) (layer : G → Fin L) (edge : G → E)
    (in_cut : ∀ g ∈ selected, edge g ∈ F)
    (unique : ∀ g ∈ selected, ∀ g' ∈ selected,
      layer g = layer g' → edge g = edge g' → g = g') :
    selected.card ≤ L * F.card := by
  classical
  let f : selected → Fin L × F := fun g => ⟨layer g, ⟨edge g, in_cut g g.property⟩⟩
  have hi : Function.Injective f := by
    intro g g' h
    apply Subtype.ext
    apply unique g g.property g' g'.property
    · exact congrArg Prod.fst h
    · exact congrArg (fun x : Fin L × F => (x.2 : E)) h
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hc

namespace LayerTags

variable {C : Circuit N M} {tail head : E → V} {host : Fin N → V}
variable (D : LayerTags C tail head host L)

noncomputable def selectedEdge (F : Finset E) (g : D.toPhysicalTags.selected F) : E :=
  Classical.choose ((D.toPhysicalTags.mem_selected F g).mp g.property)

theorem selectedEdge_spec (F : Finset E) (g : D.toPhysicalTags.selected F) :
    D.edge g = some (D.selectedEdge F g) ∧ D.selectedEdge F g ∈ F :=
  Classical.choose_spec ((D.toPhysicalTags.mem_selected F g).mp g.property)

noncomputable def selectedLayer (F : Finset E) (g : D.toPhysicalTags.selected F) : Fin L :=
  ⟨D.phase g / 2, by
    have ho := D.cross_odd g (D.selectedEdge F g) (D.selectedEdge_spec F g).1
    have hb := D.phase_bound g
    omega⟩

/-- At most one gate uses a particular physical edge in any cross layer.
The odd phase number is converted to its actual layer index, including the
empty `L=0` case, rather than assuming an independent gate-count bound. -/
theorem cut_gate_count_le (F : Finset E) :
    (D.toPhysicalTags.selected F).card ≤ L * F.card := by
  classical
  let f : D.toPhysicalTags.selected F → Fin L × F := fun g =>
    ⟨D.selectedLayer F g, ⟨D.selectedEdge F g, (D.selectedEdge_spec F g).2⟩⟩
  have hi : Function.Injective f := by
    intro g g' h
    apply Subtype.ext
    have hl : D.phase g / 2 = D.phase g' / 2 :=
      congrArg (fun x : Fin L × F => x.1.val) h
    have he : D.selectedEdge F g = D.selectedEdge F g' :=
      congrArg (fun x : Fin L × F => (x.2 : E)) h
    have ho := D.cross_odd g (D.selectedEdge F g) (D.selectedEdge_spec F g).1
    have ho' := D.cross_odd g' (D.selectedEdge F g') (D.selectedEdge_spec F g').1
    have hp : D.phase g = D.phase g' := by omega
    apply D.edge_unique g g' (D.selectedEdge F g) hp (D.selectedEdge_spec F g).1
    rw [he]
    exact (D.selectedEdge_spec F g').1
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hc

end LayerTags

#print axioms PhysicalTags.gatePath_exists
#print axioms LayerTags.realization
#print axioms marked_gate_count_le
#print axioms LayerTags.cut_gate_count_le

end LiLi.PhaseMetric
