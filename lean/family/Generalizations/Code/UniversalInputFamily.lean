import Generalizations.Code.UniversalInputBase
import Generalizations.Code.UniversalInputProduct
import InputFamilyRecursion

/-!
# The full original input graph family with an additional universal integer code

The original `FiniteInput` is retained as the exact geometric object. Its
counts, cut set, connectedness and all-undirected-path distance theorems are
reused. The new record adds actual integer code data constructed recursively
on that same graph; it does not assume that a binary code lifts integrally.
-/

namespace LiLi.Generalizations.Code.UniversalInputFamily

set_option maxHeartbeats 800000

open LiLi.InputFamily
open LiLi.InputNormalization

structure UniversalFiniteInput where
  base : FiniteInput
  [sessionsDecidable : DecidableEq base.I]
  code : CausalIntegralDuplexCode base.graph
    (fun i => base.terminal (i, false)) (fun i => base.terminal (i, true)) base.time

attribute [instance] UniversalFiniteInput.sessionsDecidable

noncomputable def baseUniversal (q : ℕ) : UniversalFiniteInput where
  base := baseInput q
  sessionsDecidable := by change DecidableEq (Fin q); infer_instance
  code := by
    change CausalIntegralDuplexCode (baseGraph q) baseSource baseSink 3
    exact CausalIntegralDuplexCode.ofShared (UniversalInputBase.baseIntegralCode q)

noncomputable def normalizedIntegralCode (U : UniversalFiniteInput) :
    CausalIntegralDuplexCode (normalizedGraph U.base)
      (fun i => Sum.inl (i, false)) (fun i => Sum.inl (i, true)) U.base.time := by
  classical
  let C := U.code.reindexSessions (Fintype.equivFin U.base.I).symm
  let C' := C.mapVertices (normalizedGraph U.base) (vertexEquiv U.base).symm
    (fun _ _ => rfl)
  exact C'.withTerminals (fun i => Sum.inl (i, false)) (fun i => Sum.inl (i, true))
    (by intro i; exact vertexEquiv_symm_terminal U.base (i, false))
    (by intro i; exact vertexEquiv_symm_terminal U.base (i, true))

noncomputable def productUniversal (U₁ U₂ : UniversalFiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : U₁.base.time ≤ a₁) (ht₂ : U₂.base.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card U₁.base.E - U₁.base.cut.card))
      (Fintype.card U₂.base.I)) (hB : B.graph.Connected) : UniversalFiniteInput := by
  classical
  let A := a₂ - 1
  have hA : A + 1 = a₂ := Nat.sub_add_cancel ha₂
  let C₁ := U₁.code.padTime a₁ ht₁
  let C₂ := (normalizedIntegralCode U₂).padTime (A + 1) (by omega)
  let C := UniversalInputProduct.productCode U₁.base.graph (U₁.base.cut : Set U₁.base.E)
    B (actualArcIndex U₁.base) (normalizedGraph U₂.base) A a₁
    (fun i => U₁.base.terminal (i, false)) (fun i => U₁.base.terminal (i, true)) C₁ C₂
  refine {
    base := finiteProduct U₁.base U₂.base a₁ a₂ ht₁ ht₂ ha₂ B hB
    sessionsDecidable := by
      change DecidableEq (Fin B.nLeft × U₁.base.I)
      infer_instance
    code := ?_ }
  exact C.padTime (a₁ * a₂) (by rw [hA])

@[simp] theorem productUniversal_base (U₁ U₂ : UniversalFiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : U₁.base.time ≤ a₁) (ht₂ : U₂.base.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card U₁.base.E - U₁.base.cut.card))
      (Fintype.card U₂.base.I)) (hB : B.graph.Connected) :
    (productUniversal U₁ U₂ a₁ a₂ ht₁ ht₂ ha₂ B hB).base =
      finiteProduct U₁.base U₂.base a₁ a₂ ht₁ ht₂ ha₂ B hB := rfl

/-- The original geometric recursion augmented with actual universal code data. -/
theorem full_universal_family_with_aux :
    ∀ h : ℕ, ∀ r : ℚ, 5 ≤ r → ∃ U : UniversalFiniteInput,
      U.base.time = codeTime h ∧ U.base.HasParameters h r ∧ 3 ≤ U.base.counts.U := by
  intro h
  induction h with
  | zero =>
      intro r hr
      refine ⟨baseUniversal (ceilingTarget r), rfl, baseInput_hasParameters r, ?_⟩
      change 3 ≤ (baseInput (ceilingTarget r)).counts.U
      rw [baseInput_counts]
      exact (base_counts_ratio hr).2
  | succ h ih =>
      intro r hr
      obtain ⟨U₁, ht₁, hp₁, hU₁⟩ := ih (3 * r) (by linarith)
      obtain ⟨U₂, ht₂, hp₂, hU₂⟩ := ih (max 5 U₁.base.counts.U) (le_max_left _ _)
      have hR₁ : 3 * r ≤ U₁.base.counts.R := hp₁.2.2
      have hR₂ : max 5 U₁.base.counts.U ≤ U₂.base.counts.R := hp₂.2.2
      have hR₂five : 5 ≤ U₂.base.counts.R := (le_max_left _ _).trans hR₂
      obtain ⟨hd, hk⟩ := cover_degree_admissible U₁.base.counts U₂.base.counts hU₁ hR₂five
      have hb := deletedDistance_lower h
      obtain ⟨B, hconn, hgirth⟩ := LiLi.HighGirth.highGirthExistence
        (2 * (U₁.base.counts.m - U₁.base.counts.f)) U₂.base.counts.k
        (deletedDistance h * deletedDistance h) hd hk (by nlinarith)
      have ha := codeTime_lower h
      have ha' : 1 ≤ codeTime h := by omega
      let U := productUniversal U₁ U₂ (codeTime h) (codeTime h)
        (le_of_eq ht₁) (le_of_eq ht₂) ha' B hconn
      have hbase : U.base = finiteProduct U₁.base U₂.base (codeTime h) (codeTime h)
          (le_of_eq ht₁) (le_of_eq ht₂) ha' B hconn := productUniversal_base _ _ _ _ _ _ _ _ _
      have ht : U.base.time = codeTime (h + 1) := by
        rw [hbase]
        exact (codeTime_succ h).symm
      refine ⟨U, ht, ⟨ht.le, ?_, ?_⟩, ?_⟩
      · rw [hbase, deletedDistance_succ]
        exact finiteProduct_distance U₁.base U₂.base (codeTime h) (codeTime h)
          (le_of_eq ht₁) (le_of_eq ht₂) ha' B hconn
          (deletedDistance h) (deletedDistance h) hp₁.2.1 hp₂.2.1 hgirth
      · change r ≤ U.base.counts.R
        rw [hbase, finiteProduct_counts]
        exact product_counts_target U₁.base.counts U₂.base.counts (codeTime h)
          B.nLeft B.nRight ha' B.left_nonempty B.right_nonempty (by omega)
          B.degree_identity (by linarith) hR₁ hR₂
      · rw [hbase, finiteProduct_counts]
        exact product_counts_U_lower U₁.base.counts U₂.base.counts (codeTime h)
          B.nLeft B.nRight ha B.left_nonempty B.right_nonempty (by omega)
          B.degree_identity hU₂

/-- The actual integer code is serialized only after the full recursion. -/
noncomputable def h3IntegralSharedCode (U : UniversalFiniteInput)
    (hp : U.base.HasParameters 3 390625) :
    CausalIntegralCode U.base.graph
      (fun i => U.base.terminal (i, false)) (fun i => U.base.terminal (i, true)) 13122 := by
  have ht := (h3_parameter_extraction U.base hp).1
  exact (U.code.padTime 6561 ht).serialize

theorem exists_h3_universal_input :
    ∃ U : UniversalFiniteInput, ∃ _C : CausalIntegralCode U.base.graph
      (fun i => U.base.terminal (i, false)) (fun i => U.base.terminal (i, true)) 13122,
      U.base.graph.OwnPairDistanceAtLeast (U.base.cut : Set U.base.E)
        (fun i => U.base.terminal (i, false)) (fun i => U.base.terminal (i, true)) 390625 ∧
      390625 * U.base.cut.card ≤ Fintype.card U.base.I := by
  obtain ⟨U, _, hp, _⟩ := full_universal_family_with_aux 3 390625 (by norm_num)
  exact ⟨U, h3IntegralSharedCode U hp, (h3_parameter_extraction U.base hp).2⟩

#print axioms normalizedIntegralCode
#print axioms productUniversal
#print axioms full_universal_family_with_aux
#print axioms exists_h3_universal_input

end LiLi.Generalizations.Code.UniversalInputFamily
