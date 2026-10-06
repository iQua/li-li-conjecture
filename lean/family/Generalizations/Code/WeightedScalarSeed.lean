import Generalizations.Code.UniversalSplitSeed
import Generalizations.Code.IntegralComponentTopology
import ComponentMetric

/-! A connected universal scalar code together with a strict positive integer metric certificate. -/
namespace LiLi.Generalizations.Code
open LiLi.InputFamily LiLi.RoutingMetric LiLi.Generalizations.BGS
open LiLi.Generalizations.Graph
open scoped BigOperators

structure WeightedScalarSeed where
  V : Type
  E : Type
  I : Type
  fintypeV : Fintype V
  fintypeE : Fintype E
  fintypeI : Fintype I
  decidableI : DecidableEq I
  graph : EdgeGraph V E
  source : I → V
  sink : I → V
  terminals : Function.Injective (fun p : I × Bool => if p.2 then sink p.1 else source p.1)
  T : ℕ
  T_pos : 0 < T
  code : @CausalIntegralCode V E I fintypeI decidableI graph source sink T
  edge_bijective : Function.Bijective code.edge
  direction_false : ∀ e, code.direction e = false
  connected : (graph.deleted ∅).Connected
  degree : ∀ v, @incidenceDegree V E fintypeE graph v ≤ 3
  leaf : ∀ p : I × Bool, @incidenceDegree V E fintypeE graph (if p.2 then sink p.1 else source p.1) = 1
  ell : E → ℤ
  ell_pos : ∀ e, 0 < ell e
  dist : I → ℤ
  dist_nonneg : ∀ i, 0 ≤ dist i
  paths : ∀ i, ∀ p : UWalk (fun e => graph.endpoint e false) (fun e => graph.endpoint e true)
    (source i) (sink i), dist i ≤ p.length ell
  surplus : (∑ e, ell e) < ∑ i, dist i
attribute [instance] WeightedScalarSeed.fintypeV WeightedScalarSeed.fintypeE WeightedScalarSeed.fintypeI WeightedScalarSeed.decidableI

namespace WeightedScalarSeed
open LiLi.ComponentCode
attribute [local instance] Classical.propDecidable

/-- Ports and incident physical edges agree in a loopless graph. -/
noncomputable def incidentEdgeEquiv {V E : Type*} [Fintype E] (G : EdgeGraph V E) (v : V) :
    IncidentPort G v ≃ {e : E // G.endpoint e false=v ∨ G.endpoint e true=v} where
  toFun p := ⟨p.val.1,by
    cases h : p.val.2
    · exact Or.inl (h ▸ p.property)
    · exact Or.inr (h ▸ p.property)⟩
  invFun e := if h : G.endpoint e.val false=v then ⟨(e.val,false),h⟩
    else ⟨(e.val,true),e.property.resolve_left h⟩
  left_inv p := by
    apply Subtype.ext
    cases h : p.val.2
    · have hv : G.endpoint p.val.1 false=v := h ▸ p.property
      simp only [dif_pos hv]
      exact Prod.ext rfl h.symm
    · have hv : G.endpoint p.val.1 true=v := h ▸ p.property
      have hn : G.endpoint p.val.1 false≠v := fun hh => G.loopless _ (hh.trans hv.symm)
      simp only [dif_neg hn]
      exact Prod.ext rfl h.symm
  right_inv e := by
    apply Subtype.ext
    dsimp
    split_ifs <;> rfl

theorem split_degree_eq {N M : ℕ} (C : LiLi.WireNetwork.Circuit N M) (v : Split.Vertex C) :
    incidenceDegree (Split.graph C) v = (Split.incident C v).card := by
  classical
  rw [incidenceDegree,Nat.card_congr (incidentEdgeEquiv (Split.graph C) v),Nat.card_eq_fintype_card]
  simp [Split.incident,Split.graph,Fintype.card_subtype]

theorem source_ne_sink (S : WeightedScalarSeed) (i : S.I) : S.source i ≠ S.sink i := by
  intro h
  have he : (i,false) = (i,true) := S.terminals (by simpa using h)
  exact Bool.false_ne_true (congrArg Prod.snd he)

theorem sessions_pos (S : WeightedScalarSeed) : 0 < Fintype.card S.I := by
  by_contra h
  have hi : IsEmpty S.I := Fintype.card_eq_zero_iff.mp (by omega)
  letI := hi
  have he : (0 : ℤ) ≤ ∑ e, S.ell e := Finset.sum_nonneg (fun e _ => le_of_lt (S.ell_pos e))
  have hs := S.surplus
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at hs
  omega

noncomputable def leafPort (S : WeightedScalarSeed) (i : S.I) : IncidentPort S.graph (S.source i) := by
  classical
  have hc : Fintype.card (IncidentPort S.graph (S.source i)) = 1 := by
    simpa [incidenceDegree,Nat.card_eq_fintype_card] using S.leaf (i,false)
  exact Classical.choice (Fintype.card_pos_iff.mp (by omega))

noncomputable def sourceLeaf (S : WeightedScalarSeed) (i : S.I) : S.E := (S.leafPort i).val.1

theorem sourceLeaf_unique (S : WeightedScalarSeed) (i : S.I) (e : S.E)
    (he : S.graph.endpoint e false = S.source i ∨ S.graph.endpoint e true = S.source i) :
    e = S.sourceLeaf i := by
  classical
  have hc : Fintype.card (IncidentPort S.graph (S.source i)) ≤ 1 := by
    simpa [incidenceDegree,Nat.card_eq_fintype_card] using le_of_eq (S.leaf (i,false))
  have hi := Fintype.card_le_one_iff.mp hc
  rcases he with he | he
  · have h := hi ⟨(e,false),he⟩ (S.leafPort i)
    exact congrArg (fun p : IncidentPort S.graph (S.source i) => p.val.1) h
  · have h := hi ⟨(e,true),he⟩ (S.leafPort i)
    exact congrArg (fun p : IncidentPort S.graph (S.source i) => p.val.1) h

end WeightedScalarSeed
end LiLi.Generalizations.Code
