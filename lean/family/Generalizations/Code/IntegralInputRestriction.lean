import Generalizations.Code.IntegralCausalCode

/-!
# Restricting independent message coordinates and zero padding

Rows are pulled back along an input-coordinate embedding. The actual schedule,
physical edges, and shared capacity budget are unchanged. This supports
heterogeneous macro-message lengths; it does not by itself prove a region-closure
or density theorem.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily
open scoped BigOperators

namespace IntegralForm

variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def restrictRow (f : J ↪ I) (c : Row I) : Row J := fun j => c (f j)

@[simp] theorem restrictRow_basis (f : J ↪ I) (j : J) :
    restrictRow f (basis (f j)) = basis j := by
  funext k
  simp [restrictRow, basis, f.injective.eq_iff]

noncomputable def extendZero [Zero A] (f : J ↪ I) (x : J → A) (i : I) : A := by
  classical
  exact if h : ∃ j, f j = i then x h.choose else 0

@[simp] theorem extendZero_apply [Zero A] (f : J ↪ I) (x : J → A) (j : J) :
    extendZero f x (f j) = x j := by
  classical
  have h : ∃ k, f k = f j := ⟨j,rfl⟩
  rw [extendZero, dite_eq_left h, f.injective h.choose_spec]

theorem evaluate_restrictRow [AddCommGroup A] (f : J ↪ I)
    (c : Row I) (x : J → A) :
    evaluate (restrictRow f c) x = evaluate c (extendZero f x) := by
  classical
  unfold evaluate
  have hs :
      ∑ i ∈ Finset.univ.map f, c i • extendZero f x i =
        ∑ i : I, c i • extendZero f x i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hnone : ¬∃ j, f j = i := by
      rintro ⟨j,hj⟩
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
    simp [extendZero, hnone]
  rw [← hs, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp [restrictRow]

end IntegralForm

namespace CausalIntegralCode

variable {V E I J : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}

/-- An actual exact integral code on the selected independent coordinates.
All omitted old coordinates are semantically fixed to zero. -/
def restrictInputs (C : CausalIntegralCode G source sink T) (f : J ↪ I) :
    CausalIntegralCode G (fun j => source (f j)) (fun j => sink (f j)) T where
  eventCount := C.eventCount
  time := C.time
  edge := C.edge
  direction := C.direction
  sourceCoeff e := IntegralForm.restrictRow f (C.sourceCoeff e)
  predecessorCoeff := C.predecessorCoeff
  payloadRow e := IntegralForm.restrictRow f (C.payloadRow e)
  source_local e j h := C.source_local e (f j) h
  predecessor_local := C.predecessor_local
  payload_row_equation e := by
    funext j
    have h := congrFun (C.payload_row_equation e) (f j)
    simpa only [IntegralForm.restrictRow, Pi.add_apply, Finset.sum_apply, Pi.smul_apply] using h
  decoderSourceCoeff i := IntegralForm.restrictRow f (C.decoderSourceCoeff (f i))
  decoderEventCoeff i := C.decoderEventCoeff (f i)
  decoder_source_local i j h := C.decoder_source_local (f i) (f j) h
  decoder_event_local i e h := C.decoder_event_local (f i) e h
  exact_decoder_row i := by
    funext j
    have h := congrFun (C.exact_decoder_row (f i)) (f j)
    simpa only [IntegralForm.restrictRow, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      IntegralForm.basis, f.injective.eq_iff] using h
  shared := C.shared

theorem restrictInputs_value {A : Type*} [AddCommGroup A]
    (C : CausalIntegralCode G source sink T) (f : J ↪ I)
    (e : Fin C.eventCount) (x : J → A) :
    (C.restrictInputs f).value e x = C.value e (IntegralForm.extendZero f x) :=
  IntegralForm.evaluate_restrictRow f (C.payloadRow e) x

end CausalIntegralCode

section HeterogeneousMessages

variable {K B : ℕ} (lengths : Fin K → ℕ) (hle : ∀ i, lengths i ≤ B)

/-- The selected source coordinates have exactly the dependent sum shape
needed for unequal message lengths. -/
def blockCoordinateEmbedding : (Σ i : Fin K, Fin (lengths i)) ↪ (Fin B × Fin K) where
  toFun p := (⟨p.2.val, lt_of_lt_of_le p.2.isLt (hle p.1)⟩,p.1)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hij : i = j := congrArg Prod.snd h
    subst j
    have hab : a = b := Fin.ext (congrArg (fun p : Fin B × Fin K => p.1.val) h)
    subst b
    rfl

variable {V E : Type*} {G : EdgeGraph V E}
variable (source sink : Fin K → V) {T : ℕ}

def restrictBlockLengths
    (C : CausalIntegralCode G
      (fun i : Fin B × Fin K => source i.2)
      (fun i : Fin B × Fin K => sink i.2) T) :
    CausalIntegralCode G
      (fun i : Σ j : Fin K, Fin (lengths j) => source i.1)
      (fun i : Σ j : Fin K, Fin (lengths j) => sink i.1) T :=
  C.restrictInputs (blockCoordinateEmbedding lengths hle)

end HeterogeneousMessages

#print axioms CausalIntegralCode.restrictInputs
#print axioms CausalIntegralCode.restrictInputs_value
#print axioms restrictBlockLengths

end LiLi.Generalizations.Code

