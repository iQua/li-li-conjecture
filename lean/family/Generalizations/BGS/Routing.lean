import Generalizations.BGS.Distance
import PathCompleteness

/-!
# Ordinary fractional routing from the uniform hop certificate

The comparator is the original `FractionalFeasible` predicate: arbitrary
nonnegative real weights on every simple undirected path, with both directions
charged to the same physical edge.  No chronological, integral, or selected
path-family restriction is introduced.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily LiLi.RoutingMetric LiLi.PathCompleteness
open scoped BigOperators

theorem uwalk_marks_zero {V E : Type*} {tail head : E → V}
    {u v : V} (p : UWalk tail head u v) : p.marks (fun _ => 0) = 0 := by
  induction p <;> simp_all [UWalk.marks]

theorem uwalk_length_one {V E : Type*} {tail head : E → V}
    {u v : V} (p : UWalk tail head u v) :
    p.length (fun _ => 1) = (p.hops : ℤ) := by
  induction p <;> simp_all [UWalk.length,UWalk.hops]

theorem uniform_hop_routing_bound {V E I : Type*}
    [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (source sink : I → V) (b : ℕ)
    (hdist : G.OwnPairDistanceAtLeast ∅ source sink b) (r : ℝ)
    (hroute : FractionalFeasible
      (tail := fun e => G.endpoint e false) (head := fun e => G.endpoint e true)
      source sink (fun _ => 1) r) :
    r * ((Fintype.card I : ℝ) * b) ≤ (Fintype.card E : ℝ) := by
  have hlower (i : I)
      (p : SimplePath (fun e => G.endpoint e false) (fun e => G.endpoint e true)
        (source i) (sink i)) :
      (b : ℝ) ≤ (p.val.length (fun _ => 1) : ℝ) := by
    have hh := deleted_distance_from_simpleGraph
      (G.deleted ∅) (fun _ : E => 0)
      (fun e _ => ⟨e,Set.notMem_empty _,Or.inl ⟨rfl,rfl⟩⟩)
      b (hdist i) p.val (uwalk_marks_zero p.val)
    rw [uwalk_length_one]
    exact_mod_cast hh
  have h := fractionalFeasible_metric_bound source sink (fun _ : E => 1)
    (fun _ : E => 1) (fun _ : I => (b : ℝ)) r
    (by intro e; norm_num) (by intro i; positivity) hlower hroute
  simpa using h

theorem uniform_hop_routing_rate_le {V E I : Type*}
    [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (source sink : I → V) (b : ℕ)
    (hI : 0 < Fintype.card I) (hb : 0 < b)
    (hdist : G.OwnPairDistanceAtLeast ∅ source sink b) (r : ℝ)
    (hroute : FractionalFeasible
      (tail := fun e => G.endpoint e false) (head := fun e => G.endpoint e true)
      source sink (fun _ => 1) r) :
    r ≤ (Fintype.card E : ℝ) / ((Fintype.card I : ℝ) * b) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card I : ℝ)*b)).mpr
  exact uniform_hop_routing_bound G source sink b hdist r hroute

theorem no_unit_routing_of_uniform_gap {V E I : Type*}
    [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (source sink : I → V) (b : ℕ)
    (hdist : G.OwnPairDistanceAtLeast ∅ source sink b)
    (hgap : Fintype.card E < Fintype.card I * b) :
    ¬ FractionalFeasible
      (tail := fun e => G.endpoint e false) (head := fun e => G.endpoint e true)
      source sink (fun _ => 1) 1 := by
  intro hroute
  have h := uniform_hop_routing_bound G source sink b hdist 1 hroute
  have hgap' : (Fintype.card E : ℝ) < (Fintype.card I : ℝ)*b := by exact_mod_cast hgap
  linarith

/-! The tensor ceiling is the product of the input uniform-hop ceilings.
The statement is about actual fractional routes on the constructed graph. -/

theorem tensor_routing_rate_le {d k : ℕ} (C : ColoredCover d k)
    {V W E I : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq W] [DecidableEq E]
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (b₁ b₂ : ℕ) (source sink : I → V)
    (hd : 0 < d) (hk : 0 < k) (hI : 0 < Fintype.card I)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (outerDistance : outer.OwnPairDistanceAtLeast ∅ source sink b₁)
    (innerDistance : inner.OwnPairDistanceAtLeast ∅
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (girth : C.GirthAtLeast (2*(b₁*b₂))) (r : ℝ)
    (hroute : FractionalFeasible
      (tail := fun e => (tensorGraph C outer inner).endpoint e false)
      (head := fun e => (tensorGraph C outer inner).endpoint e true)
      (fun li : Fin C.nLeft × I => Sum.inl (li.1,source li.2))
      (fun li : Fin C.nLeft × I => Sum.inl (li.1,sink li.2)) (fun _ => 1) r) :
    r ≤ ((d : ℝ)/((Fintype.card I : ℝ)*b₁)) *
      ((Fintype.card E : ℝ)/((k : ℝ)*b₂)) := by
  classical
  obtain ⟨q,hq,hL,hR,_,_⟩ := exists_color_multiplicity C hd hk
  have hsession : 0 < Fintype.card (Fin C.nLeft × I) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos C.left_nonempty hI
  have hr := uniform_hop_routing_rate_le (tensorGraph C outer inner)
    (fun li : Fin C.nLeft × I => Sum.inl (li.1,source li.2))
    (fun li : Fin C.nLeft × I => Sum.inl (li.1,sink li.2))
    (b₁*b₂) hsession (Nat.mul_pos hb₁ hb₂)
    (tensor_distance C outer inner b₁ b₂ source sink outerDistance innerDistance girth) r hroute
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hIR : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hI)
  have h1R : (b₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb₁)
  have h2R : (b₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb₂)
  apply hr.trans_eq
  simp only [TensorEdge,Fintype.card_prod,Fintype.card_fin,hL,hR,Nat.cast_mul]
  field_simp
  <;> ring

#print axioms uniform_hop_routing_rate_le
#print axioms no_unit_routing_of_uniform_gap
#print axioms tensor_routing_rate_le

end LiLi.Generalizations.BGS
