import Generalizations.Code.IntegralCausalCode

/-!
# An actual universal three-round input code

This uses the original finite base graph, not a replacement model. The center
sends the sum, and each sink subtracts its other-source side information.
Every identity is over the integers before alphabet interpretation.
-/

namespace LiLi.Generalizations.Code.UniversalInputBase

open LiLi.InputFamily
open scoped BigOperators

private def selectCoeff {E : Type*} [DecidableEq E] (a e : E) : ℤ :=
  if e = a then 1 else 0

private theorem sum_select {E J : Type*} [Fintype E] [Fintype J] [DecidableEq E]
    (f : J → E) (v : E → ℤ) :
    (∑ e, (∑ j, selectCoeff (f j) e) * v e) = ∑ j, v (f j) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [selectCoeff]

private theorem select_sum_support {E J : Type*} [Fintype J] [DecidableEq E]
    (f : J → E) (e : E) (h : (∑ j, selectCoeff (f j) e) ≠ 0) :
    ∃ j, e = f j := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro j _
  have hj : e ≠ f j := by intro he; exact hn ⟨j, he⟩
  simp [selectCoeff, hj]

private def centralEdge {q : ℕ} : BaseEdge q := Sum.inr (Sum.inl ())
private def sourceEdge {q : ℕ} (i : Fin q) : BaseEdge q := Sum.inl (i, false)
private def sinkEdge {q : ℕ} (i : Fin q) : BaseEdge q := Sum.inl (i, true)
private def sideEdge {q : ℕ} (p : OffDiag q) (j : Fin 3) : BaseEdge q :=
  Sum.inr (Sum.inr (p, j))

private def eventTime {q : ℕ} : BaseEdge q → Fin 3
  | Sum.inl (_, false) => 0
  | Sum.inl (_, true) => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (_, j)) => j

private def payloadRow {q : ℕ} : BaseEdge q → IntegralForm.Row (Fin q)
  | Sum.inl (i, false) => IntegralForm.basis i
  | Sum.inl (_, true) => fun _ => 1
  | Sum.inr (Sum.inl _) => fun _ => 1
  | Sum.inr (Sum.inr (p, _)) => IntegralForm.basis p.val.1

private def sourceCoeff {q : ℕ} : BaseEdge q → IntegralForm.Row (Fin q)
  | Sum.inl (i, false), j => selectCoeff i j
  | Sum.inr (Sum.inr (p, z)), j => if z = 0 then selectCoeff p.val.1 j else 0
  | _, _ => 0

private def predecessorCoeff {q : ℕ} : BaseEdge q → BaseEdge q → ℤ
  | Sum.inl (_, false), _ => 0
  | Sum.inl (_, true), e => selectCoeff centralEdge e
  | Sum.inr (Sum.inl _), e => ∑ i, selectCoeff (sourceEdge i) e
  | Sum.inr (Sum.inr (p, z)), e =>
      if z = 1 then selectCoeff (sideEdge p 0) e
      else if z = 2 then selectCoeff (sideEdge p 1) e else 0

private theorem source_local {q : ℕ} (e : BaseEdge q) (i : Fin q)
    (h : sourceCoeff e i ≠ 0) : baseSource i = baseEndpoint e false := by
  rcases e with ⟨j, b⟩ | (_ | ⟨p, z⟩)
  · cases b
    · simp [sourceCoeff, selectCoeff] at h
      subst i
      rfl
    · simp [sourceCoeff] at h
  · simp [sourceCoeff] at h
  · fin_cases z
    · simp [sourceCoeff, selectCoeff] at h
      subst i
      simp [baseEndpoint]
    · simp [sourceCoeff] at h
    · simp [sourceCoeff] at h

private theorem predecessor_local {q : ℕ} (e p : BaseEdge q)
    (h : predecessorCoeff e p ≠ 0) :
    baseEndpoint p true = baseEndpoint e false ∧
      (eventTime p).val < (eventTime e).val := by
  rcases e with ⟨j, b⟩ | (_ | ⟨s, z⟩)
  · cases b
    · simp [predecessorCoeff] at h
    · simp [predecessorCoeff, selectCoeff] at h
      subst p
      simp [centralEdge, baseEndpoint, eventTime]
  · obtain ⟨i, rfl⟩ := select_sum_support sourceEdge p h
    simp [sourceEdge, baseEndpoint, eventTime]
  · fin_cases z
    · simp [predecessorCoeff] at h
    · simp [predecessorCoeff, selectCoeff] at h
      subst p
      simp [sideEdge, baseEndpoint, eventTime]
    · simp [predecessorCoeff, selectCoeff] at h
      subst p
      simp [sideEdge, baseEndpoint, eventTime]

private theorem payload_equation {q : ℕ} (e : BaseEdge q) :
    payloadRow e = sourceCoeff e + ∑ p, predecessorCoeff e p • payloadRow p := by
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
  rcases e with ⟨j, b⟩ | (_ | ⟨s, z⟩)
  · cases b <;> simp [payloadRow, sourceCoeff, predecessorCoeff,
      selectCoeff, centralEdge, IntegralForm.basis]
  · change 1 = 0 + ∑ p, (∑ j, selectCoeff (sourceEdge j) p) * payloadRow p i
    rw [sum_select]
    simp [payloadRow, sourceEdge, IntegralForm.basis]
  · fin_cases z <;> simp [payloadRow, sourceCoeff, predecessorCoeff,
      selectCoeff, sideEdge, IntegralForm.basis]

private def otherSinkEvent {q : ℕ} (i : Fin q) (j : {j : Fin q // j ≠ i}) :
    BaseEdge q := sideEdge ⟨(j.val, i), j.property⟩ 2

private def decoderCoeff {q : ℕ} (i : Fin q) (e : BaseEdge q) : ℤ :=
  selectCoeff (sinkEdge i) e - ∑ j, selectCoeff (otherSinkEvent i j) e

private theorem decoder_local {q : ℕ} (i : Fin q) (e : BaseEdge q)
    (h : decoderCoeff i e ≠ 0) : baseEndpoint e true = baseSink i := by
  by_cases he : e = sinkEdge i
  · subst e
    rfl
  · have hs : (∑ j, selectCoeff (otherSinkEvent i j) e) ≠ 0 := by
      intro hz
      apply h
      simp only [decoderCoeff, hz, sub_zero]
      simp [selectCoeff, he]
    obtain ⟨j, rfl⟩ := select_sum_support (otherSinkEvent i) e hs
    simp [otherSinkEvent, sideEdge, baseEndpoint]

private theorem decoder_exact {q : ℕ} (i : Fin q) :
    (∑ e, decoderCoeff i e • payloadRow e) = IntegralForm.basis i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id, decoderCoeff,
    sub_mul, Finset.sum_sub_distrib]
  rw [sum_select]
  have hs : (∑ e, selectCoeff (sinkEdge i) e * payloadRow e j) = 1 := by
    simp [selectCoeff, payloadRow, sinkEdge]
  rw [hs]
  have h : (∑ z : {z : Fin q // z ≠ i}, (if j = z.val then (1 : ℤ) else 0)) +
      (if j = i then 1 else 0) = 1 := by
    have ht := (Fintype.sum_eq_add_sum_subtype_ne
      (fun z : Fin q => if j = z then (1 : ℤ) else 0) i).symm
    simpa [add_comm] using ht
  simp only [otherSinkEvent, sideEdge, payloadRow, IntegralForm.basis]
  omega

/-- A genuine three-round shared-capacity code on the original base graph. -/
noncomputable def baseIntegralCode (q : ℕ) :
    CausalIntegralCode (baseGraph q) baseSource baseSink 3 := by
  let ε : Fin (Fintype.card (BaseEdge q)) ≃ BaseEdge q := (Fintype.equivFin _).symm
  refine {
    eventCount := Fintype.card (BaseEdge q)
    time := fun e => eventTime (ε e)
    edge := ε
    direction := fun _ => false
    sourceCoeff := fun e => sourceCoeff (ε e)
    predecessorCoeff := fun e p => predecessorCoeff (ε e) (ε p)
    payloadRow := fun e => payloadRow (ε e)
    source_local := ?_
    predecessor_local := ?_
    payload_row_equation := ?_
    decoderSourceCoeff := fun _ => 0
    decoderEventCoeff := fun i e => decoderCoeff i (ε e)
    decoder_source_local := ?_
    decoder_event_local := ?_
    exact_decoder_row := ?_
    shared := ?_ }
  · exact fun e i h => source_local (ε e) i h
  · exact fun e p h => predecessor_local (ε e) (ε p) h
  · intro e
    rw [ε.sum_comp (fun p => predecessorCoeff (ε e) p • payloadRow p)]
    exact payload_equation (ε e)
  · simp
  · exact fun i e h => decoder_local i (ε e) h
  · intro i
    simp only [zero_add]
    rw [ε.sum_comp (fun e => decoderCoeff i e • payloadRow e)]
    exact decoder_exact i
  · intro e p h
    exact ε.injective (congrArg Prod.snd h)

#print axioms baseIntegralCode

end LiLi.Generalizations.Code.UniversalInputBase
