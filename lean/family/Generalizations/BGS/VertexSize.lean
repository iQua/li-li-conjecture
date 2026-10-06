import Generalizations.BGS.AmplificationArithmetic

/-! Actual vertex-size bounds and unboundedness of the constructed family. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

open LiLi.InputFamily

noncomputable def vertexCount (S : ScalarInstance) : ℕ := Fintype.card S.Vertex

theorem endpoint_surjective (S : ScalarInstance) :
    Function.Surjective (fun p : Fin S.m × Bool => S.graph.endpoint p.1 p.2) := by
  intro v
  let i : Fin S.k := ⟨0,S.k_pos⟩
  let u : S.Vertex := Sum.inl (i,false)
  by_cases hv : v = u
  · refine ⟨S.leafPorts.port (i,false),?_⟩
    rw [hv]
    exact S.leafPorts.endpoint (i,false)
  · obtain ⟨p⟩ := S.connected v u
    have hn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv
    obtain ⟨w,h,p',_⟩ := SimpleGraph.Walk.not_nil_iff.mp hn
    obtain ⟨e,_,h | h⟩ := h
    · exact ⟨(e,false),h.1⟩
    · exact ⟨(e,true),h.1⟩

theorem vertexCount_le_two_m (S : ScalarInstance) : S.vertexCount ≤ 2*S.m := by
  have h := Fintype.card_le_of_surjective _ S.endpoint_surjective
  simpa [vertexCount,Nat.mul_comm] using h

theorem b_lt_vertexCount (S : ScalarInstance) : S.b < S.vertexCount := by
  classical
  let i : Fin S.k := ⟨0,S.k_pos⟩
  obtain ⟨p⟩ := S.connected (Sum.inl (i,false)) (Sum.inl (i,true))
  let q := p.bypass
  have hp : q.IsPath := p.bypass_isPath
  have hl : q.length + 1 ≤ S.vertexCount := by
    have hh := Finset.card_le_univ q.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup,SimpleGraph.Walk.length_support] at hh
    exact hh
  have hd := S.distance i q
  omega

theorem vertexCount_pos (S : ScalarInstance) : 0 < S.vertexCount :=
  lt_trans S.b_pos S.b_lt_vertexCount

theorem ceiling_lt_one_iff (S : ScalarInstance) : S.ceiling < 1 ↔ S.m < S.k*S.b := by
  have hd : (0:ℝ) < S.k*S.b := mul_pos (Nat.cast_pos.mpr S.k_pos) (Nat.cast_pos.mpr S.b_pos)
  rw [ceiling,div_lt_one hd]
  exact_mod_cast Iff.rfl

theorem three_le_b_of_gap (S : ScalarInstance) (h : S.ceiling < 1) : 3 ≤ S.b := by
  have hm := S.ceiling_lt_one_iff.mp h
  have hk := S.two_k_le_m
  by_contra hb
  have hmul := Nat.mul_le_mul_left S.k (show S.b ≤ 2 by omega)
  omega

/-- The family contains arbitrarily large actual vertex sets. -/
theorem iterate_vertexCount_unbounded (S : ScalarInstance) (h : S.ceiling < 1) (N : ℕ) :
    N < (S.iterate N).vertexCount := by
  have hb : 1 < S.b := by have := S.three_le_b_of_gap h; omega
  have hpow : 2^N < S.b^(2^N) := Nat.lt_pow_self hb
  have hN : N < 2^N := Nat.lt_two_pow_self
  have hv := (S.iterate N).b_lt_vertexCount
  rw [iterate_b] at hv
  omega

#print axioms vertexCount_le_two_m
#print axioms iterate_vertexCount_unbounded

end LiLi.Generalizations.BGS.ScalarInstance
