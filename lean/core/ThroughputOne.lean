import LeafCapacity
import SubdivisionCode
import ComponentCode
import Mathlib

/-! Exact binary-linear, fixed-schedule throughput as a supremum of actual
finite block codes. Session count is fixed; B bits per session vary. -/
namespace LiLi.ThroughputOne
open LiLi.InputFamily LiLi.WireNetwork

structure LeafData {V E : Type*} (G : EdgeGraph V E) (v : V) where
  edge : E
  side : Bool
  incident : G.endpoint edge side = v
  unique : ∀ e b, G.endpoint e b = v → e = edge

namespace LeafData
variable {V E : Type*} {G : EdgeGraph V E}

def restrict (A : V → Prop) [DecidablePred A]
    (closed : ∀ e, A (G.endpoint e false) ↔ A (G.endpoint e true))
    (v : ComponentCode.Vertex A) (L : LeafData G v.1) :
    LeafData (ComponentCode.graph A closed) v where
  edge := ⟨L.edge, ComponentCode.endpoint_allowed A closed L.edge L.side false (L.incident.symm ▸ v.2)⟩
  side := L.side
  incident := Subtype.ext L.incident
  unique e b h := Subtype.ext (L.unique e.1 b (congrArg Subtype.val h))

end LeafData

section Rates
variable {V E : Type*} (G : EdgeGraph V E) {K : ℕ} (source sink : Fin K → V)

/-- The rates of actual finite exact binary-linear block protocols on fixed
macro-session terminals. B* K indexes message bits, not additional unicast pairs. -/
def achievableRates : Set ℝ := {r | ∃ B T : ℕ,
  ∃ C : CausalBinaryCode G (fun i : Fin B × Fin K => source i.2)
    (fun i : Fin B × Fin K => sink i.2) T,
    C.SharedCapacity ∧ r = (B : ℝ) / T}

theorem achievable_le_one (j : Fin K) (L : LeafData G (source j)) (away : sink j ≠ source j)
    {r : ℝ} (hr : r ∈ achievableRates G source sink) : r ≤ 1 := by
  obtain ⟨B,T,C,hShared,rfl⟩ := hr
  let select : Fin B ↪ (Fin B × Fin K) := ⟨fun b => (b,j),fun b c h => congrArg Prod.fst h⟩
  have hb := LeafCapacity.source_leaf_bound C hShared (source j) L.edge L.unique
    select (fun _ => rfl) (fun _ => away)
  by_cases ht : T = 0
  · simp [ht]
  · have hp : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero ht
    apply (div_le_one hp).2
    exact_mod_cast hb

/-- Fixed additive delay is negligible without assuming a limiting code exists. -/
theorem finite_rates_cofinal (delay : ℕ) {u : ℝ} (hu : u < 1) :
    ∃ B : ℕ, u < (B : ℝ) / (B + delay) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max (0 : ℝ) (u * delay / (1-u)))
  have hbpos : (0 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hdiv : u * delay / (1-u) < (B : ℝ) := (le_max_right _ _).trans_lt hB
  have hh : u * delay < (B : ℝ) * (1-u) := (div_lt_iff₀ (by linarith)).mp hdiv
  refine ⟨B, (lt_div_iff₀ (show (0 : ℝ) < (B : ℝ) + delay by positivity)).mpr ?_⟩
  nlinarith

/-- Throughput one in the precise exact binary-linear fixed-schedule class. -/
theorem isLUB_one (j : Fin K) (L : LeafData G (source j)) (away : sink j ≠ source j)
    (delay : ℕ)
    (codes : ∀ B : ℕ, ∃ C : CausalBinaryCode G
      (fun i : Fin B × Fin K => source i.2) (fun i : Fin B × Fin K => sink i.2) (B+delay),
      C.SharedCapacity) : IsLUB (achievableRates G source sink) 1 := by
  constructor
  · intro r hr
    exact achievable_le_one G source sink j L away hr
  · intro u hu
    by_contra hn
    have hult : u < 1 := lt_of_not_ge hn
    obtain ⟨B,hB⟩ := finite_rates_cofinal delay hult
    obtain ⟨C,hShared⟩ := codes B
    have hm : (B : ℝ) / (B+delay) ∈ achievableRates G source sink := by
      refine ⟨B,B+delay,C,hShared,?_⟩
      simp
    have hh := hu hm
    linarith

end Rates

section ConcreteLeaves
variable {N M : ℕ} (W : Circuit N M)

noncomputable def wireSourceLeaf (r : Fin N) : LeafData (WireCode.graph W) (W.input r) where
  edge := LeafCapacity.sourceEdge W r
  side := false
  incident := by simp [LeafCapacity.sourceEdge, Circuit.tail]
  unique := LeafCapacity.wire_sole_edge W r

noncomputable def subdivisionSourceLeaf (r : Fin N) :
    LeafData (SubdivisionCode.graph W) (Sum.inl (W.input r)) where
  edge := (LeafCapacity.sourceEdge W r,false)
  side := false
  incident := by simp [LeafCapacity.sourceEdge, Circuit.tail]
  unique := by
    rintro ⟨e,h⟩ b he
    cases h <;> cases b
    · have he' := LeafCapacity.wire_sole_edge W r e false (Sum.inl.inj he)
      simp [he']
    · simp [SubdivisionCode.graph, PrivateSubdivision.subHead] at he
    · simp [SubdivisionCode.graph, PrivateSubdivision.subTail] at he
    · exact (W.head_ne_input e r (Sum.inl.inj he)).elim

theorem wire_throughput_one (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), W.state x M (P r) = x r)
    (j : Fin N) : IsLUB (achievableRates (WireCode.graph W) W.input (fun r => W.output (P r))) 1 := by
  apply isLUB_one _ _ _ j (wireSourceLeaf W j) (W.input_ne_output j (P j)).symm M
  intro B
  exact ⟨WireCode.finiteBlockCode W B P hP,WireCode.finiteBlockCode_shared W B P hP⟩

theorem subdivision_throughput_one (P : Equiv.Perm (Fin N))
    (hP : ∀ (x : Fin N → Bit) (r : Fin N), W.state x M (P r) = x r)
    (j : Fin N) : IsLUB (achievableRates (SubdivisionCode.graph W)
      (fun r => Sum.inl (W.input r)) (fun r => Sum.inl (W.output (P r)))) 1 := by
  have ha : (Sum.inl (W.output (P j)) : SubdivisionCode.Vertex W) ≠ Sum.inl (W.input j) := by
    intro h
    exact (W.input_ne_output j (P j)).symm (Sum.inl.inj h)
  apply isLUB_one _ _ _ j (subdivisionSourceLeaf W j) ha (2*(M+1))
  intro B
  exact ⟨SubdivisionCode.finiteBlockCode W B P hP,SubdivisionCode.finiteBlockCode_shared W B P hP⟩

end ConcreteLeaves

#print axioms isLUB_one
#print axioms wire_throughput_one
#print axioms subdivision_throughput_one

section ConnectedComponents
attribute [local instance] Classical.propDecidable
variable {N M : ℕ} (W : Circuit N M) (P : Equiv.Perm (Fin N))
  (hP : ∀ (x : Fin N → Bit) (r : Fin N), W.state x M (P r) = x r)
  (root : SubdivisionCode.Vertex W)

abbrev ComponentSession := {r : Fin N //
  ComponentCode.component (SubdivisionCode.graph W) root (Sum.inl (W.input r))}

noncomputable def componentSessionAt : Fin (Fintype.card (ComponentSession W root)) ≃ ComponentSession W root :=
  (Fintype.equivFin _).symm

noncomputable def componentSource (j : Fin (Fintype.card (ComponentSession W root))) :
    ComponentCode.Vertex (ComponentCode.component (SubdivisionCode.graph W) root) :=
  ⟨Sum.inl (W.input (componentSessionAt W root j).1),(componentSessionAt W root j).2⟩

noncomputable def componentSink (j : Fin (Fintype.card (ComponentSession W root))) :
    ComponentCode.Vertex (ComponentCode.component (SubdivisionCode.graph W) root) :=
  ⟨Sum.inl (W.output (P (componentSessionAt W root j).1)),
    ComponentCode.subdivision_pairs_inside W P hP root _ (componentSessionAt W root j).2⟩

/-- Every nonempty connected component of the private subdivision has exact
binary-linear throughput one for all its retained macro-sessions. -/
theorem connected_component_throughput_one
    (j : Fin (Fintype.card (ComponentSession W root))) :
    IsLUB (achievableRates
      (ComponentCode.graph (ComponentCode.component (SubdivisionCode.graph W) root)
        (ComponentCode.component_closed (SubdivisionCode.graph W) root))
      (componentSource W root) (componentSink W P hP root)) 1 := by
  let A := ComponentCode.component (SubdivisionCode.graph W) root
  let closed := ComponentCode.component_closed (SubdivisionCode.graph W) root
  let L := LeafData.restrict A closed (componentSource W root j)
    (subdivisionSourceLeaf W (componentSessionAt W root j).1)
  have away : componentSink W P hP root j ≠ componentSource W root j := by
    intro h
    have hv := Sum.inl.inj (congrArg Subtype.val h)
    exact (W.input_ne_output _ _).symm hv
  apply isLUB_one _ _ _ j L away (2*(M+1))
  intro B
  exact ⟨(ComponentCode.subdivisionComponentProtocol W B P hP root).code,
    (ComponentCode.subdivisionComponentProtocol W B P hP root).shared⟩

end ConnectedComponents

#print axioms connected_component_throughput_one

end LiLi.ThroughputOne
