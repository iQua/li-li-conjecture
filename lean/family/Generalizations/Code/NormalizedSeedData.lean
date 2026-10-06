import Generalizations.Code.ConnectedWeightedSeed
import Generalizations.Graph.LeafMetricNormalization
import Generalizations.Graph.VariableSubdivisionMetric
import Generalizations.Graph.VariableSubdivisionTopology
import Generalizations.Code.VariableSubdivisionCode

/-! Concrete leaf padding and even variable subdivision yield a uniform hop-distance seed. -/
namespace LiLi.Generalizations.Code.WeightedScalarSeed
open LiLi.InputFamily LiLi.RoutingMetric LiLi.Generalizations.Graph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def level (S : WeightedScalarSeed) : ℕ := (∑ i, S.dist i).toNat

theorem total_positive (S : WeightedScalarSeed) : 0 < ∑ i, S.dist i :=
  (Finset.sum_nonneg (fun e _ => le_of_lt (S.ell_pos e))).trans_lt S.surplus

@[simp] theorem level_cast (S : WeightedScalarSeed) : (S.level : ℤ) = ∑ i, S.dist i :=
  Int.toNat_of_nonneg (le_of_lt S.total_positive)

theorem level_pos (S : WeightedScalarSeed) : 0 < S.level := by
  have h := S.total_positive
  rw [← S.level_cast] at h
  exact_mod_cast h

theorem dist_le_level (S : WeightedScalarSeed) (i : S.I) : S.dist i ≤ (S.level : ℤ) := by
  rw [level_cast]
  exact Finset.single_le_sum (fun j _ => S.dist_nonneg j) (Finset.mem_univ i)

noncomputable def paddedLength (S : WeightedScalarSeed) : S.E → ℤ :=
  LeafMetricNormalization.padded S.sourceLeaf S.ell S.dist S.level

theorem paddedLength_pos (S : WeightedScalarSeed) (e : S.E) : 0 < S.paddedLength e :=
  LeafMetricNormalization.padded_positive S.sourceLeaf S.ell S.dist S.level S.ell_pos S.dist_le_level e

theorem paddedLength_budget (S : WeightedScalarSeed) :
    (∑ e, S.paddedLength e) < Fintype.card S.I*(S.level : ℤ) :=
  LeafMetricNormalization.padded_budget_lt S.sourceLeaf S.ell S.dist S.level S.surplus

theorem paddedLength_distance (S : WeightedScalarSeed) (i : S.I)
    (p : UWalk (fun e => S.graph.endpoint e false) (fun e => S.graph.endpoint e true)
      (S.source i) (S.sink i)) : (S.level : ℤ) ≤ p.length S.paddedLength :=
  LeafMetricNormalization.padded_distance _ _ S.source S.sink S.sourceLeaf S.ell S.dist S.level
    S.dist_le_level S.sourceLeaf_unique S.source_ne_sink S.paths i p

noncomputable def extra (S : WeightedScalarSeed) (e : S.E) : ℕ := 2*(S.paddedLength e).toNat-2

@[simp] theorem extra_length (S : WeightedScalarSeed) (e : S.E) :
    S.extra e+2 = 2*(S.paddedLength e).toNat := by
  have h := S.paddedLength_pos e
  have ht : (0 : ℤ) < ((S.paddedLength e).toNat : ℤ) := by
    simpa [Int.toNat_of_nonneg (le_of_lt h)] using h
  have hn : 0 < (S.paddedLength e).toNat := by exact_mod_cast ht
  unfold extra
  omega

@[simp] theorem extra_length_cast (S : WeightedScalarSeed) (e : S.E) :
    ((S.extra e+2 : ℕ) : ℤ) = 2*S.paddedLength e := by
  rw [extra_length]
  simp [Int.toNat_of_nonneg (le_of_lt (S.paddedLength_pos e))]

abbrev NormalVertex (S : WeightedScalarSeed) := VariableSubdivision.Vertex (V := S.V) S.extra
abbrev NormalEdge (S : WeightedScalarSeed) := VariableSubdivision.Edge S.extra
noncomputable def normalGraph (S : WeightedScalarSeed) := VariableSubdivision.graph S.graph S.extra
noncomputable def normalSource (S : WeightedScalarSeed) (i : S.I) : S.NormalVertex := Sum.inl (S.source i)
noncomputable def normalSink (S : WeightedScalarSeed) (i : S.I) : S.NormalVertex := Sum.inl (S.sink i)

noncomputable def normalCode (S : WeightedScalarSeed) :
    CausalIntegralCode S.normalGraph S.normalSource S.normalSink
      (S.T*VariableSubdivisionCode.scale S.extra) :=
  VariableSubdivisionCode.code S.code S.edge_bijective S.direction_false S.extra

theorem normal_edge_card (S : WeightedScalarSeed) :
    (Fintype.card S.NormalEdge : ℤ) = 2*∑ e, S.paddedLength e := by
  rw [VariableSubdivision.edge_card]
  simp only [Nat.cast_sum,extra_length_cast,Finset.mul_sum]

theorem normal_budget (S : WeightedScalarSeed) :
    (Fintype.card S.NormalEdge : ℤ) < Fintype.card S.I*((2*S.level : ℕ) : ℤ) := by
  rw [normal_edge_card]
  have h := S.paddedLength_budget
  push_cast
  nlinarith

theorem walk_length_double {V E : Type*} (tail head : E → V) (ell : E → ℤ)
    {u v : V} (p : UWalk tail head u v) :
    p.length (fun e => 2*ell e) = 2*p.length ell := by
  induction p with
  | nil => simp [UWalk.length]
  | forward e p ih => simp [UWalk.length,ih]; ring
  | backward e p ih => simp [UWalk.length,ih]; ring

theorem normal_distance (S : WeightedScalarSeed) :
    S.normalGraph.OwnPairDistanceAtLeast ∅ S.normalSource S.normalSink (2*S.level) := by
  intro i p
  have reach : ∀ v, Nonempty (UWalk (fun e => S.graph.endpoint e false)
      (fun e => S.graph.endpoint e true) (S.source i) v) := by
    intro v
    obtain ⟨w⟩ := S.connected.preconnected (S.source i) v
    exact ⟨WeightedWalkPotential.ofSimpleWalk S.graph w⟩
  have hd : ∀ w : UWalk (fun e => S.graph.endpoint e false) (fun e => S.graph.endpoint e true)
      (S.source i) (S.sink i), ((2*S.level : ℕ) : ℤ) ≤ w.length (fun e => ((S.extra e+2 : ℕ) : ℤ)) := by
    intro w
    simp only [extra_length_cast,walk_length_double]
    have h := S.paddedLength_distance i w
    push_cast
    linarith
  have hp := VariableSubdivision.walk_lower S.graph S.extra (S.source i) (S.sink i)
    ((2*S.level : ℕ) : ℤ) reach hd (WeightedWalkPotential.ofSimpleWalk S.normalGraph p)
  have hn : 2*S.level ≤ (WeightedWalkPotential.ofSimpleWalk S.normalGraph p).hops := by
    exact_mod_cast hp
  exact hn.trans_eq (WeightedWalkPotential.ofSimpleWalk_hops S.normalGraph p)

#print axioms normalCode
#print axioms normal_budget
#print axioms normal_distance
end LiLi.Generalizations.Code.WeightedScalarSeed
