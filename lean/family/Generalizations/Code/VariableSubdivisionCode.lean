import Generalizations.Graph.VariableSubdivision
import Generalizations.Code.IntegralLocalKnowledge

/-! An actual one-use-per-edge integral code on every private variable-length subdivision. -/
namespace LiLi.Generalizations.Code.VariableSubdivisionCode
open LiLi.InputFamily LiLi.Generalizations.Graph
open scoped BigOperators
variable {V E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T) (hbij : Function.Bijective C.edge)
  (hdir : ∀ p, C.direction p = false) (a : E → ℕ)

noncomputable def oldEvent : E ≃ Fin C.eventCount := (Equiv.ofBijective C.edge hbij).symm
@[simp] theorem oldEvent_edge (p : Fin C.eventCount) : oldEvent C hbij (C.edge p) = p :=
  (Equiv.ofBijective C.edge hbij).symm_apply_apply p
@[simp] theorem edge_oldEvent (e : E) : C.edge (oldEvent C hbij e) = e :=
  (Equiv.ofBijective C.edge hbij).apply_symm_apply e

def scale : ℕ := (∑ e, (a e+2))+1

theorem length_lt_scale (e : E) : a e+1 < scale a := by
  have h : a e+2 ≤ ∑ f, (a f+2) :=
    Finset.single_le_sum (fun f _ => Nat.zero_le (a f+2)) (Finset.mem_univ e)
  unfold scale
  omega

noncomputable def eventAt : Fin (Fintype.card (VariableSubdivision.Edge a)) ≃ VariableSubdivision.Edge a :=
  (Fintype.equivFin _).symm
noncomputable def eventIndex (e : VariableSubdivision.Edge a) :
    Fin (Fintype.card (VariableSubdivision.Edge a)) := (eventAt a).symm e
@[simp] theorem eventAt_index (e : VariableSubdivision.Edge a) : eventAt a (eventIndex a e) = e :=
  (eventAt a).apply_symm_apply e

noncomputable def rawTime (e : VariableSubdivision.Edge a) : ℕ :=
  (C.time (oldEvent C hbij e.1)).val*scale a+e.2.val

theorem rawTime_lt (e : VariableSubdivision.Edge a) : rawTime C hbij a e < T*scale a := by
  have ht := (C.time (oldEvent C hbij e.1)).isLt
  have hj := e.2.isLt
  have hs := length_lt_scale a e.1
  have hm := Nat.mul_le_mul_right (scale a) (Nat.succ_le_of_lt ht)
  unfold rawTime
  nlinarith

noncomputable def time (p : Fin (Fintype.card (VariableSubdivision.Edge a))) : Fin (T*scale a) :=
  ⟨rawTime C hbij a (eventAt a p),rawTime_lt C hbij a (eventAt a p)⟩
noncomputable def payload (p : Fin (Fintype.card (VariableSubdivision.Edge a))) : IntegralForm.Row I :=
  C.payloadRow (oldEvent C hbij (eventAt a p).1)

noncomputable def known (v : VariableSubdivision.Vertex (V := V) a) (t : ℕ) :
    Submodule ℤ (IntegralForm.Row I) :=
  IntegralKnowledge.known (Sum.inl ∘ source)
    (fun p => VariableSubdivision.head G a (eventAt a p))
    (fun p => (time C hbij a p).val) (payload C hbij a) v t

theorem last_known (p : Fin C.eventCount) (t : ℕ)
    (ht : rawTime C hbij a (VariableSubdivision.last a (C.edge p)) < t) :
    C.payloadRow p ∈ known C hbij a (Sum.inl (G.endpoint (C.edge p) true)) t := by
  have h := IntegralKnowledge.received_known (Sum.inl ∘ source)
    (fun q => VariableSubdivision.head G a (eventAt a q))
    (fun q => (time C hbij a q).val) (payload C hbij a)
    (eventIndex a (VariableSubdivision.last a (C.edge p)))
    (t := t) (by simpa [time] using ht)
  simp only [eventAt_index,VariableSubdivision.head_last] at h
  simpa only [known,payload,eventAt_index,VariableSubdivision.last,oldEvent_edge] using h

theorem predecessor_time (e p : Fin C.eventCount) (ht : C.time p < C.time e) :
    rawTime C hbij a (VariableSubdivision.last a (C.edge p)) <
      (C.time e).val*scale a := by
  have hs := length_lt_scale a (C.edge p)
  have hm := Nat.mul_le_mul_right (scale a) (Nat.succ_le_of_lt ht)
  simp only [rawTime,VariableSubdivision.last,oldEvent_edge,Fin.val_last]
  nlinarith

include hdir
theorem send_known (e : VariableSubdivision.Edge a) :
    C.payloadRow (oldEvent C hbij e.1) ∈
      known C hbij a (VariableSubdivision.tail G a e) (rawTime C hbij a e) := by
  by_cases hj : e.2.val = 0
  · have htail : VariableSubdivision.tail G a e = Sum.inl (G.endpoint e.1 false) := by
      rw [VariableSubdivision.tail,dif_pos hj]
    rw [htail]
    apply C.substituted_payload_mem (LinearMap.id : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row I)
    · intro i hi
      have hloc := C.source_local (oldEvent C hbij e.1) i hi
      simp only [hdir,edge_oldEvent] at hloc
      have h := IntegralKnowledge.source_known (Sum.inl ∘ source)
        (fun p => VariableSubdivision.head G a (eventAt a p))
        (fun p => (time C hbij a p).val) (payload C hbij a) i (rawTime C hbij a e)
      simpa [known,hloc] using h
    · intro p hp
      obtain ⟨hloc,ht⟩ := C.predecessor_local (oldEvent C hbij e.1) p hp
      simp only [hdir,Bool.not_false,edge_oldEvent] at hloc
      have htime := predecessor_time C hbij a (oldEvent C hbij e.1) p ht
      have hh := last_known C hbij a p (rawTime C hbij a e) (by
        change rawTime C hbij a (VariableSubdivision.last a (C.edge p)) <
          (C.time (oldEvent C hbij e.1)).val*scale a+e.2.val
        exact htime.trans_le (Nat.le_add_right _ _))
      simpa only [LinearMap.id_apply,hloc] using hh
  · let f : VariableSubdivision.Edge a := ⟨e.1,⟨e.2.val-1,by have := e.2.isLt; omega⟩⟩
    have htime : rawTime C hbij a f < rawTime C hbij a e := by
      dsimp [rawTime,f]
      omega
    have hh := IntegralKnowledge.received_known (Sum.inl ∘ source)
      (fun p => VariableSubdivision.head G a (eventAt a p))
      (fun p => (time C hbij a p).val) (payload C hbij a) (eventIndex a f)
      (t := rawTime C hbij a e) (by simpa [time] using htime)
    have he : VariableSubdivision.head G a f = VariableSubdivision.tail G a e := by
      have hn : f.2.val ≠ a f.1+1 := by dsimp [f]; have := e.2.isLt; omega
      rw [VariableSubdivision.head,dif_neg hn,VariableSubdivision.tail,dif_neg hj]
    simpa only [known,eventAt_index,payload,he] using hh

theorem decode_known (i : I) :
    IntegralForm.basis i ∈ known C hbij a (Sum.inl (sink i)) (T*scale a) := by
  apply C.substituted_decoder_mem (LinearMap.id : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row I)
  · intro j hj
    have h := IntegralKnowledge.source_known (Sum.inl ∘ source)
      (fun p => VariableSubdivision.head G a (eventAt a p))
      (fun p => (time C hbij a p).val) (payload C hbij a) j (T*scale a)
    simpa [known,C.decoder_source_local i j hj] using h
  · intro p hp
    have hloc := C.decoder_event_local i p hp
    simp only [hdir,Bool.not_false] at hloc
    simpa only [LinearMap.id_apply,hloc] using
      last_known C hbij a p (T*scale a) (rawTime_lt C hbij a _)

noncomputable def code : CausalIntegralCode (VariableSubdivision.graph G a)
    (Sum.inl ∘ source) (Sum.inl ∘ sink) (T*scale a) := by
  apply CausalIntegralCode.ofLocalKnowledge _ _ _ _
    (Fintype.card (VariableSubdivision.Edge a)) (time C hbij a) (eventAt a)
    (fun _ => false) (payload C hbij a)
  · intro p q h
    exact (eventAt a).injective (congrArg Prod.snd h)
  · intro p
    exact send_known C hbij hdir a (eventAt a p)
  · exact decode_known C hbij hdir a

theorem code_edge_bijective : Function.Bijective (code C hbij hdir a).edge := (eventAt a).bijective

theorem code_direction (p : Fin (code C hbij hdir a).eventCount) :
    (code C hbij hdir a).direction p = false := rfl

#print axioms code
#print axioms code_edge_bijective
end LiLi.Generalizations.Code.VariableSubdivisionCode
