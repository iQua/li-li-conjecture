import Generalizations.BGS.ScalarInstance
import Generalizations.Code.IntegralBlockProtocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact routing-ceiling recurrence and finite coding rates on actual iterates. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

open LiLi.InputFamily LiLi.PathCompleteness LiLi.Generalizations.Code

noncomputable def ceiling (S : ScalarInstance) : ℝ := (S.m : ℝ) / (S.k*S.b)

theorem ceiling_pos (S : ScalarInstance) : 0 < S.ceiling :=
  div_pos (Nat.cast_pos.mpr S.m_pos) (mul_pos (Nat.cast_pos.mpr S.k_pos) (Nat.cast_pos.mpr S.b_pos))

theorem routing_rate_le (S : ScalarInstance) [DecidableEq S.W] (r : ℝ)
    (h : FractionalFeasible
      (tail := fun e => S.graph.endpoint e false) (head := fun e => S.graph.endpoint e true)
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) (fun _ => 1) r) :
    r ≤ S.ceiling := by
  classical
  simpa [ceiling] using uniform_hop_routing_rate_le S.graph
    (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) S.b
    (by simpa using S.k_pos) S.b_pos S.distance r h

theorem tensorStep_ceiling (S : ScalarInstance) (C : ColoredCover S.m S.k)
    (hc : C.graph.Connected) (hg : C.GirthAtLeast (2*(S.b*S.b))) :
    (S.tensorStep C hc hg).ceiling = S.ceiling^2 := by
  obtain ⟨q,hq,hL,hR,_⟩ := exists_color_multiplicity C S.m_pos S.k_pos
  have hk : (S.k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.k_pos)
  have hb : (S.b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.b_pos)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [ceiling,tensorStep_k,tensorStep_m,tensorStep_b,hL,hR,Nat.cast_mul]
  field_simp

@[simp] theorem amplify_ceiling (S : ScalarInstance) : S.amplify.ceiling = S.ceiling^2 :=
  tensorStep_ceiling S S.chosenCover S.chosenCover_spec.1 S.chosenCover_spec.2.1

@[simp] theorem amplify_b (S : ScalarInstance) : S.amplify.b = S.b*S.b := rfl

@[simp] theorem amplify_T (S : ScalarInstance) : S.amplify.T = S.T*S.T := rfl

theorem iterate_ceiling (S : ScalarInstance) (n : ℕ) :
    (S.iterate n).ceiling = S.ceiling^(2^n) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,amplify_ceiling,ih,← pow_mul]
    congr 1

theorem iterate_b (S : ScalarInstance) (n : ℕ) : (S.iterate n).b = S.b^(2^n) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,amplify_b,ih,← pow_two,← pow_mul]
    congr 1

theorem amplify_m_bound (S : ScalarInstance) :
    S.amplify.m ≤ S.m*S.m*(2*(S.m+1)^(2*(S.b*S.b))+1) := by
  change (S.tensorStep _ _ _).m ≤ _
  rw [tensorStep_m]
  have h := Nat.mul_le_mul_right S.m S.chosenCover_spec.2.2.2
  rw [max_eq_left S.k_le_m] at h
  nlinarith

noncomputable def blockProtocol (S : ScalarInstance) (B : ℕ) (hB : 0 < B) :
    IntegralBlockProtocol S.graph S.k B (B+S.T) where
  sessions_pos := S.k_pos
  bits_pos := hB
  duration_pos := by omega
  sessionSource i := Sum.inl (i,false)
  sessionSink i := Sum.inl (i,true)
  terminals_injective := by
    have hfun : (fun p : Fin S.k × Bool => if p.2 then Sum.inl (p.1,true) else Sum.inl (p.1,false)) =
        (Sum.inl : Fin S.k × Bool → S.Vertex) := by
      funext p
      rcases p with ⟨i,b⟩
      cases b <;> rfl
    rw [hfun]
    exact Sum.inl_injective
  code := S.code.pipeline S.edge_bijective.1 B

/-- Actual positive finite block protocols achieve every common rate below one. -/
theorem finite_rates_approach_one (S : ScalarInstance) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : ℕ, 0 < B ∧ Nonempty (IntegralBlockProtocol S.graph S.k B (B+S.T)) ∧
      r < (B : ℝ) / (B+S.T) := by
  have hd : 0 < 1-r := by linarith
  obtain ⟨B,hB⟩ := exists_nat_gt (r*S.T/(1-r)+1)
  have hq : 0 ≤ r*S.T/(1-r) := div_nonneg (mul_nonneg hr0 (Nat.cast_nonneg _)) hd.le
  have hBpos : 0 < B := by exact_mod_cast (show (0:ℝ) < B by linarith)
  refine ⟨B,hBpos,⟨S.blockProtocol B hBpos⟩,?_⟩
  have hm : r*S.T < (B:ℝ)*(1-r) := (div_lt_iff₀ hd).mp (by linarith)
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < B+S.T)).mpr
  nlinarith

#print axioms iterate_ceiling
#print axioms amplify_m_bound
#print axioms finite_rates_approach_one

end LiLi.Generalizations.BGS.ScalarInstance
