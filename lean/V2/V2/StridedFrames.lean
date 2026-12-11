import InputFamily

namespace V2.StridedFrames
open LiLi.InputFamily
open scoped BigOperators

variable {V E I : Type*} [Fintype I] {G : EdgeGraph V E} {source sink : I → V} {T : Nat}
  (C : CausalBinaryCode G source sink T) (B K : Nat)

private def splitEv : Fin (B * C.eventCount) ≃ Fin B × Fin C.eventCount :=
  finProdFinEquiv.symm

private def shiftedTime (e : Fin (B * C.eventCount)) : Fin (K*(B-1)+T) :=
  ⟨K*(splitEv C B e).1.val + (C.time (splitEv C B e).2).val, by
    have hb : (splitEv C B e).1.val ≤ B-1 := by
      have hlt := (splitEv C B e).1.isLt
      omega
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left K hb) (C.time (splitEv C B e).2).isLt⟩

private noncomputable def pickInput (b : Fin B) : ((Fin B × I) → Bit) →ₗ[Bit] (I → Bit) :=
  LinearMap.pi (fun i => LinearMap.proj (b,i))

@[simp] private theorem pickInput_apply (b : Fin B) (x : (Fin B × I) → Bit) (i : I) :
    pickInput (I:=I) B b x i = x (b,i) := by simp [pickInput]

private theorem frame_sum {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    (b : J) (f : J → K → Bit) :
    (∑ a : J × K, if a.1 = b then f a.1 a.2 else 0) = ∑ k : K, f b k := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ a : J, ∑ k : K, if a = b then f a k else 0) =
        ∑ a : J, if a = b then ∑ k : K, f a k else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = b <;> simp [h]
    _ = ∑ k : K, f b k := by simp

private theorem event_sum (b : Fin B) (f : Fin B → Fin C.eventCount → Bit) :
    (∑ p : Fin (B*C.eventCount), if (splitEv C B p).1 = b then
      f (splitEv C B p).1 (splitEv C B p).2 else 0) = ∑ p, f b p := by
  calc
    _ = ∑ q : Fin B × Fin C.eventCount, if q.1 = b then f q.1 q.2 else 0 :=
      Fintype.sum_equiv (splitEv C B) _ _ (by intro p; rfl)
    _ = _ := frame_sum b f

private theorem shifted_inj (hk : 0 < K)
    (hone : Function.Injective (fun e => (C.edge e, (C.time e).val % K))) :
    Function.Injective (fun e : Fin (B*C.eventCount) =>
      (shiftedTime C B K e, C.edge (splitEv C B e).2)) := by
  intro e p h
  have ht := congrArg (fun a => a.1.val) h
  have hr := congrArg (fun x : Nat => x % K) ht
  simp only [shiftedTime, Nat.mul_add_mod] at hr
  have h2 : (splitEv C B e).2 = (splitEv C B p).2 :=
    hone (Prod.ext (congrArg Prod.snd h) hr)
  have h1 : (splitEv C B e).1 = (splitEv C B p).1 := by
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hk
    apply Nat.add_right_cancel (m := (C.time (splitEv C B p).2).val)
    simpa only [shiftedTime, h2] using ht
  exact (splitEv C B).injective (Prod.ext h1 h2)

/-- Copy a finite frame at stride K. One physical edge/residue is reserved
for each event; different directions do not create extra budget. -/
noncomputable def shiftedCode (hk : 0 < K)
    (hone : Function.Injective (fun e => (C.edge e, (C.time e).val % K))) :
    CausalBinaryCode G (fun i : Fin B × I => source i.2)
      (fun i : Fin B × I => sink i.2) (K*(B-1)+T) where
  eventCount := B * C.eventCount
  time := shiftedTime C B K
  edge := fun e => C.edge (splitEv C B e).2
  direction := fun e => C.direction (splitEv C B e).2
  sourceCoeff := fun e i =>
    if i.1 = (splitEv C B e).1 then C.sourceCoeff (splitEv C B e).2 i.2 else 0
  predecessorCoeff := fun e p =>
    if (splitEv C B p).1 = (splitEv C B e).1 then
      C.predecessorCoeff (splitEv C B e).2 (splitEv C B p).2 else 0
  payload := fun e => (C.payload (splitEv C B e).2).comp (pickInput B (splitEv C B e).1)
  source_local := by
    intro e i h
    split at h
    · exact C.source_local _ _ h
    · exact False.elim (h rfl)
  predecessor_local := by
    intro e p h
    split at h
    · rename_i hs
      have hh := C.predecessor_local _ _ h
      refine ⟨hh.1, ?_⟩
      exact (by simpa only [shiftedTime, hs] using
        Nat.add_lt_add_left hh.2 (K*(splitEv C B e).1.val))
    · exact False.elim (h rfl)
  payload_equation := by
    intro e x
    simp only [LinearMap.comp_apply]
    rw [C.payload_equation]
    congr 1
    · symm
      simpa only [ite_mul, zero_mul, pickInput_apply] using
        frame_sum (splitEv C B e).1 (fun b i => C.sourceCoeff (splitEv C B e).2 i * x (b, i))
    · symm
      simpa only [ite_mul, zero_mul] using
        event_sum C B (splitEv C B e).1
          (fun b p => C.predecessorCoeff (splitEv C B e).2 p * C.payload p (pickInput B b x))
  decoderSourceCoeff := fun i j =>
    if j.1 = i.1 then C.decoderSourceCoeff i.2 j.2 else 0
  decoderEventCoeff := fun i p =>
    if (splitEv C B p).1 = i.1 then C.decoderEventCoeff i.2 (splitEv C B p).2 else 0
  decoder_source_local := by
    intro i j h
    split at h
    · exact C.decoder_source_local _ _ h
    · exact False.elim (h rfl)
  decoder_event_local := by
    intro i p h
    split at h
    · exact C.decoder_event_local _ _ h
    · exact False.elim (h rfl)
  exact_decoder := by
    intro i x
    simp only [LinearMap.comp_apply]
    have hs := frame_sum i.1 (fun b j => C.decoderSourceCoeff i.2 j * x (b, j))
    have hp := event_sum C B i.1 (fun b p => C.decoderEventCoeff i.2 p * C.payload p (pickInput B b x))
    simp only [ite_mul, zero_mul]
    rw [hs, hp]
    simpa using C.exact_decoder i.2 (pickInput B i.1 x)
  fullDuplexBudget := by
    intro e p h
    exact shifted_inj C B K hk hone (congrArg (fun a => (a.1,a.2.1)) h)

/-- No physical cable can carry two frame events at the same absolute slot.
The direction is not part of this capacity test. -/
theorem shifted_shared (hk : 0 < K)
    (hone : Function.Injective (fun e => (C.edge e, (C.time e).val % K))) :
    (shiftedCode C B K hk hone).SharedCapacity := shifted_inj C B K hk hone

#print axioms shiftedCode
#print axioms shifted_shared
end V2.StridedFrames
