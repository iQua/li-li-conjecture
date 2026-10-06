import Generalizations.BGS.MatchingSwitch
import Generalizations.BGS.FiniteCycleOptimization
import Generalizations.BGS.ConnectedCoverBound

/-!
# Elementary quantitative colored-cover existence

The construction optimizes within a fixed finite permutation-cover space.
A color-preserving switch deletes a shortest cycle without creating any
cycle at most as short. All comparisons use actual vertex traces.
-/

namespace LiLi.Generalizations.BGS

open SimpleGraph LiLi.InputFamily

set_option maxHeartbeats 800000

theorem exists_permutation_high_girth (d k q g : ℕ)
    (hq : 2*(max d k+1)^g < q) :
    ∃ π : CoverPermutations d k q,
      ∀ w (p : (permutationGraph π).Walk w w), p.IsCycle → g+1 ≤ p.length := by
  classical
  let rank (π : CoverPermutations d k q) := truncatedGirth (permutationGraph π) g
  let cost (π : CoverPermutations d k q) := (cycleTraces (permutationGraph π) (rank π)).card
  obtain ⟨π,hmax,hmin⟩ := exists_max_rank_min_cost rank cost
  refine ⟨π,?_⟩
  intro w p hp
  by_contra hbad
  have hrg : rank π ≤ g := (truncatedGirth_le_cycle g p hp).trans (by omega)
  obtain ⟨w₀,c,hc,hclen⟩ := (truncatedGirth_spec (permutationGraph π) g).resolve_left (by
    change rank π ≠ g+1
    omega)
  let r := rank π
  have hr : 0 < r := by
    change 0 < truncatedGirth (permutationGraph π) g
    rw [← hclen]
    have := hc.three_le_length
    omega
  have hg : ∀ z (p : (permutationGraph π).Walk z z), p.IsCycle → r ≤ p.length :=
    fun _ p hp => truncatedGirth_le_cycle g p hp
  obtain ⟨b,a,z,he⟩ := cycle_contains_matching_edge π c hc
  let u := coverLeft (d := d) b z
  let v := coverRight (k := k) a (π b a z)
  obtain ⟨x,hx,hy⟩ := exists_distant_matching_edge π b a g u v hq
  have hzx : z ≠ x := by
    intro hz
    subst x
    exact hx (Finset.mem_union_left _ (center_mem_radiusBall (permutationGraph π) g u))
  let τ := switchMatching π b a z x
  let G := permutationGraph π
  let H := permutationGraph τ
  let xx := coverLeft (d := d) b x
  let yy := coverRight (k := k) a (π b a x)
  have farUY : ∀ p : G.Walk u yy, g < p.length := by
    intro q
    exact walk_length_gt_of_not_mem_radiusBall G q
      (fun h => hy (Finset.mem_union_left _ h))
  have farVY : ∀ p : G.Walk v yy, g < p.length := by
    intro q
    exact walk_length_gt_of_not_mem_radiusBall G q
      (fun h => hy (Finset.mem_union_right _ h))
  have farVX : ∀ p : G.Walk v xx, g < p.length := by
    intro q
    exact walk_length_gt_of_not_mem_radiusBall G q
      (fun h => hx (Finset.mem_union_right _ h))
  have old₁ : G.Adj u v := rfl
  have old₂ : G.Adj xx yy := rfl
  have new₁ : H.Adj u yy := switch_new_left π b a z x
  have new₂ : H.Adj xx v := switch_new_right π b a z x
  have retain : ∀ e, e ∈ H.edgeSet → e ≠ s(u,yy) → e ≠ s(xx,v) →
      e ∈ G.edgeSet ∧ e ≠ s(u,v) ∧ e ≠ s(xx,yy) :=
    switch_retains_old π b a z x
  have shortOld : ∀ z₀ (c' : H.Walk z₀ z₀), c'.IsCycle → c'.length ≤ r →
      ∀ e, e ∈ c'.edges → e ∈ G.edgeSet := by
    intro z₀ c' hc' hl
    exact short_switch_cycle_uses_old_edges hr hrg old₁ old₂ new₁ new₂ hg retain
      farUY farVY farVX c' hc' hl
  have lower : r ≤ rank τ := by
    apply truncatedGirth_lower_of_no_short_cycles H (by omega)
    intro z₀ c' hc'
    by_cases hl : c'.length ≤ r
    · have htrans := shortOld z₀ c' hc' hl
      have hh := hg z₀ (c'.transfer G htrans) (hc'.transfer htrans)
      exact hh.trans_eq (Walk.length_transfer c' htrans)
    · omega
  have same : rank τ = r := (hmax τ).antisymm lower
  have sub : cycleTraces H r ⊆ cycleTraces G r :=
    cycleTraces_subset_of_transfer (fun z₀ c' hc' hl => shortOld z₀ c' hc' (by omega))
  obtain ⟨f,hs⟩ := walk_has_support_function c hclen
  have hf : f ∈ cycleTraces G r := (mem_cycleTraces G r f).mpr ⟨w₀,c,hc,hs⟩
  have hdel : ¬ H.Adj u v := switch_deletes_old_left π b a z x hzx
  have hnot : f ∉ cycleTraces H r := by
    intro h
    exact cycle_trace_absent_of_deleted_edge c hs he hdel ((mem_cycleTraces H r f).mp h)
  have strict : cycleTraces H r ⊂ cycleTraces G r := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro h
    exact hnot (h.symm ▸ hf)
  have hcard := Finset.card_lt_card strict
  have hcost := hmin τ same
  change (cycleTraces G r).card ≤ (cycleTraces H (rank τ)).card at hcost
  rw [same] at hcost
  omega

/-- Quantitative connected covers with both side-size bounds retained. -/
theorem exists_bounded_connected_cover (d k g : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ C : ColoredCover d k, C.graph.Connected ∧ C.GirthAtLeast g ∧
      C.nLeft ≤ k * (2*(max d k+1)^g+1) ∧
      C.nRight ≤ d * (2*(max d k+1)^g+1) := by
  classical
  let q := 2*(max d k+1)^g+1
  obtain ⟨π,hπ⟩ := exists_permutation_high_girth d k q g (by dsimp [q]; omega)
  have hq : 0 < q := by dsimp [q]; omega
  let C := permutationCover d k q hd hk hq π
  have hC : C.GirthAtLeast g := by
    intro w p hp
    let e := (permutationCoverIso π hd hk hq).symm
    have hh := hπ (e w) (p.map e.toHom) (hp.map e.injective)
    simp only [Walk.length_map] at hh
    omega
  obtain ⟨D,hD,hg,hL,hR⟩ := connected_cover_of_cover_bounded C hd hk hC
  exact ⟨D,hD,hg,hL,hR⟩

#print axioms exists_permutation_high_girth
#print axioms exists_bounded_connected_cover

end LiLi.Generalizations.BGS
