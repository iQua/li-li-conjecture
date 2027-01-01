import NineSites.Main
import NineSites.Loss.Prices
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-! # Fractional routing from prices, for given rates -/
namespace NineSites
open Finset

open Classical in
/-- The rates `a` are fractionally routable in the network `G` within the capacities `cap`. The
site `x` is placed at the vertex `ι x`. Demands between different components have rate zero, and
there is a finite probability mixture of path systems for the others whose expected load is at
most the capacity on every edge. -/
def Routable {U V I : Type} [Fintype U] [Fintype I] (G : SimpleGraph U) (ι : V → U)
    (src dst : I → V) (a : I → ℝ) (cap : Sym2 U → ℝ) : Prop :=
  (∀ i, ¬ G.Reachable (ι (src i)) (ι (dst i)) → a i = 0) ∧
  ∃ (B : Type) (_ : Fintype B) (weight : B → ℝ)
    (route : B → ∀ i : {i // G.Reachable (ι (src i)) (ι (dst i))},
      G.Path (ι (src i.1)) (ι (dst i.1))),
    (∀ b, 0 ≤ weight b) ∧ ∑ b, weight b = 1 ∧
    ∀ e, ∑ b, weight b * ∑ i, ((route b i).1.edges.count e : ℝ) * a i.1 ≤ cap e

variable {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I]

open Classical in
/-- The inequalities that make rates routable: for all edge lengths `w` and every semimetric below
the lengths of walks. -/
def Priced (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (a : I → ℝ) (cap : Sym2 U → ℝ) :
    Prop :=
  ∀ w : Sym2 U → ℝ, (∀ e, 0 ≤ w e) → ∀ d : V → V → ℝ, Semimetric d →
    (∀ x y (q : G.Walk (ι x) (ι y)), d x y ≤ (q.edges.map w).sum) →
    ∑ i, d (src i) (dst i) * a i ≤ ∑ e, w e * cap e

open Classical in
/-- **Flow duality** for given rates. -/
theorem routable_of_priced (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (cap : Sym2 U → ℝ) (hprice : Priced G ι src dst a cap) :
    Routable G ι src dst a cap := by
  have hz : ∀ i, ¬ G.Reachable (ι (src i)) (ι (dst i)) → a i = 0 := by
    let d : V → V → ℝ := fun x y => if G.Reachable (ι x) (ι y) then 0 else 1
    have hd : Semimetric d := by
      refine ⟨fun x => by simp [d], fun x y => by simp only [d, G.reachable_comm], fun x y z => ?_⟩
      simp only [d]
      by_cases h1 : G.Reachable (ι x) (ι y) <;> by_cases h2 : G.Reachable (ι y) (ι z)
      · simp [h1, h2, h1.trans h2]
      · simp only [h1, h2, if_true, if_false]; split_ifs <;> norm_num
      · simp only [h1, h2, if_true, if_false]; split_ifs <;> norm_num
      · simp only [h1, h2, if_false]; split_ifs <;> norm_num
    have h := hprice (fun _ => 0) (fun _ => le_rfl) d hd (fun x y q => by
      have : G.Reachable (ι x) (ι y) := ⟨q⟩
      simp [d, this])
    simp only [zero_mul, sum_const_zero] at h
    have hnn : ∀ i ∈ (univ : Finset I), 0 ≤ d (src i) (dst i) * a i := fun i _ =>
      mul_nonneg (hd.nonneg _ _) (ha i)
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm h (sum_nonneg hnn)) i (mem_univ i)
    simpa [d, hi] using this
  refine ⟨hz, ?_⟩
  let J := {i // G.Reachable (ι (src i)) (ι (dst i))}
  let R := ∀ i : J, G.Path (ι (src i.1)) (ι (dst i.1))
  let load : R → Sym2 U → ℝ := fun r e => ∑ i, ((r i).1.edges.count e : ℝ) * a i.1
  refine FractionalRouting.exists_fractional_mixture load cap fun w hw => ?_
  -- shortest paths
  let len : ∀ {x y : U}, G.Walk x y → ℝ := fun p => (p.edges.map w).sum
  have hlen0 : ∀ {x y : U} (p : G.Walk x y), 0 ≤ len p := fun p =>
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨e, _, rfl⟩; exact hw e)
  have hcount : ∀ {x y : U} (p : G.Walk x y), len p = ∑ e, w e * (p.edges.count e : ℝ) := by
    intro x y p
    simp only [len]
    rw [sum_list_map_count]
    rw [← sum_subset (subset_univ p.edges.toFinset)]
    · exact sum_congr rfl fun e _ => by rw [nsmul_eq_mul, mul_comm]
    · intro e _ he
      rw [List.count_eq_zero_of_not_mem (by simpa using he)]
      simp
  have hbyp : ∀ {x y : U} (p : G.Walk x y), len p.bypass ≤ len p := by
    intro x y p
    simp only [len]
    exact List.Sublist.sum_le_sum (p.edges_bypass_sublist_edges.map w)
      (by simp only [List.mem_map]; rintro _ ⟨e, _, rfl⟩; exact hw e)
  have hmin : ∀ x y : U, G.Reachable x y → ∃ p : G.Path x y, ∀ q : G.Walk x y, len p.1 ≤ len q := by
    intro x y h
    obtain ⟨q0⟩ := h
    haveI : Nonempty (G.Path x y) := ⟨q0.toPath⟩
    obtain ⟨p, hp⟩ := Finite.exists_min (fun p : G.Path x y => len p.1)
    exact ⟨p, fun q => (hp q.toPath).trans (hbyp q)⟩
  let K : ℝ := ∑ e, w e
  have hK0 : 0 ≤ K := sum_nonneg fun e _ => hw e
  have hpK : ∀ {x y : U} (p : G.Path x y), len p.1 ≤ K := by
    intro x y p
    rw [hcount]
    refine sum_le_sum fun e _ => ?_
    have h1 : p.1.edges.count e ≤ 1 := List.nodup_iff_count_le_one.1 p.2.isTrail.edges_nodup e
    have h2 : (p.1.edges.count e : ℝ) ≤ 1 := by exact_mod_cast h1
    exact mul_le_of_le_one_right (hw e) h2
  let δ : U → U → ℝ := fun x y => if h : G.Reachable x y then len (hmin x y h).choose.1 else K
  have hδ : ∀ {x y : U} (q : G.Walk x y), δ x y ≤ len q := by
    intro x y q
    have h : G.Reachable x y := ⟨q⟩
    simp only [δ, dif_pos h]
    exact (hmin x y h).choose_spec q
  have hδeq : ∀ x y (h : G.Reachable x y), ∃ p : G.Path x y, δ x y = len p.1 := by
    intro x y h
    exact ⟨(hmin x y h).choose, by simp only [δ, dif_pos h]⟩
  have hδ0 : ∀ x y, 0 ≤ δ x y := by
    intro x y
    by_cases h : G.Reachable x y
    · obtain ⟨p, hp⟩ := hδeq x y h
      rw [hp]; exact hlen0 _
    · simp only [δ, dif_neg h]; exact hK0
  have hδK : ∀ x y, δ x y ≤ K := by
    intro x y
    by_cases h : G.Reachable x y
    · obtain ⟨p, hp⟩ := hδeq x y h
      rw [hp]; exact hpK p
    · simp only [δ, dif_neg h]; exact le_rfl
  have hrev : ∀ x y, δ x y ≤ δ y x := by
    intro x y
    by_cases h : G.Reachable y x
    · obtain ⟨p, hp⟩ := hδeq y x h
      rw [hp]
      refine (hδ p.1.reverse).trans (le_of_eq ?_)
      simp only [len, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]
    · have h' : ¬ G.Reachable x y := fun h' => h h'.symm
      simp only [δ, dif_neg h, dif_neg h']; exact le_rfl
  have hδm : Semimetric fun x y : V => δ (ι x) (ι y) := by
    refine ⟨fun x => ?_, fun x y => le_antisymm (hrev _ _) (hrev _ _), fun x y z => ?_⟩
    · refine le_antisymm ((hδ (SimpleGraph.Walk.nil)).trans (by simp [len])) (hδ0 _ _)
    · by_cases h1 : G.Reachable (ι x) (ι y) <;> by_cases h2 : G.Reachable (ι y) (ι z)
      · obtain ⟨p, hp⟩ := hδeq _ _ h1
        obtain ⟨q, hq⟩ := hδeq _ _ h2
        simp only [hp, hq]
        refine (hδ (p.1.append q.1)).trans (le_of_eq ?_)
        simp only [len, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
      · have : δ (ι y) (ι z) = K := by simp only [δ, dif_neg h2]
        have := hδK (ι x) (ι z); have := hδ0 (ι x) (ι y); linarith
      · have : δ (ι x) (ι y) = K := by simp only [δ, dif_neg h1]
        have := hδK (ι x) (ι z); have := hδ0 (ι y) (ι z); linarith
      · have : δ (ι x) (ι y) = K := by simp only [δ, dif_neg h1]
        have := hδK (ι x) (ι z); have := hδ0 (ι y) (ι z); linarith
  have hP := hprice w hw _ hδm (fun x y q => hδ q)
  choose r hr using fun i : J => hδeq _ _ i.2
  refine ⟨r, ?_⟩
  have e1 : ∑ e, w e * load r e = ∑ i : J, δ (ι (src i.1)) (ι (dst i.1)) * a i.1 := by
    simp only [load, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hr i, hcount, sum_mul]
    exact sum_congr rfl fun e _ => by ring
  have e2 : ∑ i : J, δ (ι (src i.1)) (ι (dst i.1)) * a i.1 =
      ∑ i, δ (ι (src i)) (ι (dst i)) * a i := by
    rw [← sum_filter_add_sum_filter_not univ
      (fun i => G.Reachable (ι (src i)) (ι (dst i))), sum_eq_zero
      (s := filter (fun i => ¬ G.Reachable (ι (src i)) (ι (dst i))) univ)
      (fun i hi => by rw [hz i (by simpa using hi), mul_zero]), add_zero]
    exact (sum_subtype (filter (fun i => G.Reachable (ι (src i)) (ι (dst i))) univ)
      (fun i => by simp) (fun i => δ (ι (src i)) (ι (dst i)) * a i)).symm
  rw [e1, e2]
  exact hP

open Classical in
/-- The lowered rates of a protocol with losses are routable. -/
theorem priced_of_soft [Fintype τ] [LinearOrder τ] {C : ℝ}
    (hs : ∀ d : V → V → ℝ, Semimetric d → SoftPrice d C)
    (P : Noisy V I τ) (G : SimpleGraph U) (ι : V → U)
    (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t))) (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) :
    Priced G ι P.src P.dst (P.left C) cap := by
  intro w hw d hd hdq
  have hcount : ∀ {x y : U} (p : G.Walk x y),
      (p.edges.map w).sum = ∑ e, w e * (p.edges.count e : ℝ) := by
    intro x y p
    rw [sum_list_map_count]
    rw [← sum_subset (subset_univ p.edges.toFinset)]
    · exact sum_congr rfl fun e _ => by rw [nsmul_eq_mul, mul_comm]
    · intro e _ he
      rw [List.count_eq_zero_of_not_mem (by simpa using he)]
      simp
  refine (hs d hd I τ P).trans ?_
  calc _ ≤ ∑ t, ((walk t).edges.map w).sum * P.cost t :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hdq _ _ (walk t)) (P.cost_nonneg t)
    _ = ∑ e, w e * ∑ t, ((walk t).edges.count e : ℝ) * P.cost t := by
        simp only [mul_sum, hcount, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun e _ => sum_congr rfl fun t _ => by ring
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcap e) (hw e)

end NineSites
