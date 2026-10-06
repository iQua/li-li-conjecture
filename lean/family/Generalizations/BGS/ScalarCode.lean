import Generalizations.BGS.TensorGraph
import Generalizations.Code.IntegralPipeline

/-!
# Actual integer scalar-code composition on the one-way tensor

Each inner copy runs exactly once, at the time offset of its fixed outer
edge color.  This is different from running a full transport phase for every
outer round: it preserves one use per physical edge.  Exact integer-row
substitution handles correlated payloads, and the local-knowledge reifier
constructs all causal coefficients and the shared-capacity schedule.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily LiLi.Generalizations.Code

set_option maxHeartbeats 800000

noncomputable def scalarTensorCode {d k : ℕ} (B : ColoredCover d k)
    {V W E I : Type*} [Fintype I] [DecidableEq I]
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (source sink : I → V) {T₁ T₂ : ℕ}
    (C₁ : CausalIntegralCode outer source sink T₁)
    (C₂ : CausalIntegralCode inner (fun j => Sum.inl (j,false))
      (fun j => Sum.inl (j,true)) T₂)
    (houterEdge : Function.Bijective C₁.edge)
    (houterDirection : ∀ e, C₁.direction e = false)
    (hinnerEdge : Function.Injective C₂.edge) :
    CausalIntegralCode (tensorGraph B outer inner)
      (fun li : Fin B.nLeft × I => Sum.inl (li.1,source li.2))
      (fun li : Fin B.nLeft × I => Sum.inl (li.1,sink li.2)) (T₁*T₂) := by
  classical
  let σ : Fin C₁.eventCount ≃ Fin d := Equiv.ofBijective C₁.edge houterEdge
  let oe : Fin B.nRight → Fin C₁.eventCount := fun r => σ.symm (B.rightType r)
  have oe_edge (r : Fin B.nRight) : C₁.edge (oe r) = B.rightType r :=
    σ.apply_symm_apply _
  let n := B.nRight*C₂.eventCount
  let ε : Fin n ≃ (Fin B.nRight × Fin C₂.eventCount) := finProdFinEquiv.symm
  let tm : Fin n → Fin (T₁*T₂) := fun e =>
    finProdFinEquiv (C₁.time (oe (ε e).1),C₂.time (ε e).2)
  let ed : Fin n → TensorEdge B E := fun e => ((ε e).1,C₂.edge (ε e).2)
  let dr : Fin n → Bool := fun e => C₂.direction (ε e).2
  let src : Fin B.nLeft × I → TensorVertex B V W := fun li => Sum.inl (li.1,source li.2)
  let snk : Fin B.nLeft × I → TensorVertex B V W := fun li => Sum.inl (li.1,sink li.2)
  let P : Fin B.nRight → IntegralForm.Row (Fin k) →ₗ[ℤ] IntegralForm.Row (Fin B.nLeft × I) :=
    fun r => IntegralForm.substitute (fun j =>
      IntegralForm.insertCopy (B.edgeEquiv.symm (r,j)).1 (C₁.payloadRow (oe r)))
  have P_basis (r : Fin B.nRight) (j : Fin k) :
      P r (IntegralForm.basis j) =
        IntegralForm.insertCopy (B.edgeEquiv.symm (r,j)).1 (C₁.payloadRow (oe r)) :=
    IntegralForm.substitute_basis _ _
  let py : Fin n → IntegralForm.Row (Fin B.nLeft × I) :=
    fun e => P (ε e).1 (C₂.payloadRow (ε e).2)
  let rcv : Fin n → TensorVertex B V W :=
    fun e => (tensorGraph B outer inner).endpoint (ed e) (!(dr e))
  let K : TensorVertex B V W → ℕ → Submodule ℤ (IntegralForm.Row (Fin B.nLeft × I)) :=
    IntegralKnowledge.known src rcv (fun e => (tm e).val) py
  have run (r : Fin B.nRight)
      (hk : ∀ l, IntegralForm.insertCopy l (C₁.payloadRow (oe r)) ∈
        K (Sum.inl (l,outer.endpoint (C₁.edge (oe r)) false)) ((C₁.time (oe r)).val*T₂)) :=
    C₂.placed_subroutine_correct src rcv (fun e => (tm e).val) py
      (innerEmbedding B outer.endpoint r) ((C₁.time (oe r)).val*T₂)
      (fun e => ε.symm (r,e)) (P r)
      (by intro e; simp [tm,finProdFinEquiv,Nat.mul_comm,Nat.add_comm])
      (by intro e; simp [rcv,ed,dr,tensorGraph])
      (by intro e; simp [py])
      (by
        intro j
        rw [P_basis]
        simpa only [innerEmbedding,oe_edge] using hk (B.edgeEquiv.symm (r,j)).1)
  have packetKnown (t : ℕ)
      (hist : ∀ l e, (C₁.time e).val < t →
        IntegralForm.insertCopy l (C₁.payloadRow e) ∈
          K (Sum.inl (l,outer.endpoint (C₁.edge e) true)) (t*T₂))
      (l : Fin B.nLeft) (e : Fin C₁.eventCount) (htime : (C₁.time e).val = t) :
      IntegralForm.insertCopy l (C₁.payloadRow e) ∈
        K (Sum.inl (l,outer.endpoint (C₁.edge e) false)) (t*T₂) := by
    apply C₁.substituted_payload_mem (IntegralForm.insertCopy l)
    · intro i hi
      have hs := C₁.source_local e i hi
      rw [houterDirection e] at hs
      have hh := IntegralKnowledge.source_known src rcv (fun e => (tm e).val) py (l,i) (t*T₂)
      simpa [K,src,hs] using hh
    · intro p hp
      obtain ⟨hloc,ht⟩ := C₁.predecessor_local e p hp
      simp only [houterDirection,Bool.not_false] at hloc
      have hh := hist l p (by omega)
      simpa only [Bool.not_false,hloc] using hh
  have history : ∀ t : ℕ, t ≤ T₁ → ∀ l e, (C₁.time e).val < t →
      IntegralForm.insertCopy l (C₁.payloadRow e) ∈
        K (Sum.inl (l,outer.endpoint (C₁.edge e) true)) (t*T₂) := by
    intro t
    induction t with
    | zero => intro _ l e he; omega
    | succ t ih =>
      intro ht l e he
      have hist := ih (by omega)
      by_cases hearly : (C₁.time e).val < t
      · exact IntegralKnowledge.mono _ _ _ _ _
          (Nat.mul_le_mul_right T₂ (by omega)) (hist l e hearly)
      · have heq : (C₁.time e).val = t := by omega
        let rj := B.edgeEquiv (l,C₁.edge e)
        have hoe : oe rj.1 = e := by
          apply σ.injective
          change C₁.edge (oe rj.1) = C₁.edge e
          rw [oe_edge]
          exact B.first_color l (C₁.edge e)
        have hk : ∀ l', IntegralForm.insertCopy l' (C₁.payloadRow (oe rj.1)) ∈
            K (Sum.inl (l',outer.endpoint (C₁.edge (oe rj.1)) false))
              ((C₁.time (oe rj.1)).val*T₂) := by
          intro l'
          rw [hoe,heq]
          exact packetKnown t hist l' e heq
        have hh := (run rj.1 hk).2 rj.2
        have hh' : IntegralForm.insertCopy l (C₁.payloadRow e) ∈
            K (Sum.inl (l,outer.endpoint (C₁.edge e) true)) (t*T₂+T₂) := by
          rw [P_basis] at hh
          simpa only [hoe,heq,innerEmbedding,rj,B.edgeEquiv.symm_apply_apply,
            B.first_color] using hh
        simpa [Nat.succ_mul] using hh'
  have edge_injective : Function.Injective ed := by
    intro e p h
    change ((ε e).1,C₂.edge (ε e).2) = ((ε p).1,C₂.edge (ε p).2) at h
    have hr : (ε e).1 = (ε p).1 := congrArg (fun z : Fin B.nRight × E => z.1) h
    have he : (ε e).2 = (ε p).2 := hinnerEdge (congrArg Prod.snd h)
    exact ε.injective (Prod.ext hr he)
  have budget : Function.Injective (fun e => (tm e,ed e)) := by
    intro e p h
    exact edge_injective (congrArg Prod.snd h)
  refine CausalIntegralCode.ofLocalKnowledge (tensorGraph B outer inner)
    src snk (T₁*T₂) n tm ed dr py budget ?_ ?_
  · intro e
    let r := (ε e).1
    let t := (C₁.time (oe r)).val
    have hist := history t (Nat.le_of_lt (C₁.time (oe r)).isLt)
    have hk : ∀ l, IntegralForm.insertCopy l (C₁.payloadRow (oe r)) ∈
        K (Sum.inl (l,outer.endpoint (C₁.edge (oe r)) false)) ((C₁.time (oe r)).val*T₂) :=
      fun l => packetKnown t hist l (oe r) rfl
    have hh := (run r hk).1 (ε e).2
    simpa [py,tm,ed,dr,rcv,K,tensorGraph,finProdFinEquiv,r,Nat.mul_comm,Nat.add_comm] using hh
  · rintro ⟨l,i⟩
    suffices h : IntegralForm.insertCopy l (IntegralForm.basis i) ∈
        K (Sum.inl (l,sink i)) (T₁*T₂) by
      simpa [snk,K] using h
    apply C₁.substituted_decoder_mem (IntegralForm.insertCopy l)
    · intro j hj
      have hh := IntegralKnowledge.source_known src rcv (fun e => (tm e).val) py (l,j) (T₁*T₂)
      simpa [K,src,C₁.decoder_source_local i j hj] using hh
    · intro e he
      have hloc := C₁.decoder_event_local i e he
      simp only [houterDirection,Bool.not_false] at hloc
      have hh := history T₁ le_rfl l e (C₁.time e).isLt
      simpa only [Bool.not_false,hloc] using hh


section Preservation

variable {d k : ℕ} (B : ColoredCover d k)
    {V W E I : Type*} [Fintype I] [DecidableEq I]
    (outer : EdgeGraph V (Fin d))
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E)
    (source sink : I → V) {T₁ T₂ : ℕ}
    (C₁ : CausalIntegralCode outer source sink T₁)
    (C₂ : CausalIntegralCode inner (fun j => Sum.inl (j,false))
      (fun j => Sum.inl (j,true)) T₂)
    (houterEdge : Function.Bijective C₁.edge)
    (houterDirection : ∀ e, C₁.direction e = false)
    (hinnerEdge : Function.Injective C₂.edge)

theorem scalarTensorCode_edge_injective : Function.Injective
    (scalarTensorCode B outer inner source sink C₁ C₂ houterEdge houterDirection hinnerEdge).edge := by
  intro e p h
  change ((finProdFinEquiv.symm e).1,C₂.edge (finProdFinEquiv.symm e).2) =
    ((finProdFinEquiv.symm p).1,C₂.edge (finProdFinEquiv.symm p).2) at h
  apply finProdFinEquiv.symm.injective
  exact Prod.ext (congrArg (fun z : Fin B.nRight × E => z.1) h)
    (hinnerEdge (congrArg Prod.snd h))

theorem scalarTensorCode_edge_bijective (hsurj : Function.Surjective C₂.edge) :
    Function.Bijective
      (scalarTensorCode B outer inner source sink C₁ C₂ houterEdge houterDirection hinnerEdge).edge := by
  refine ⟨scalarTensorCode_edge_injective B outer inner source sink C₁ C₂
    houterEdge houterDirection hinnerEdge, ?_⟩
  rintro ⟨r,e⟩
  obtain ⟨i,hi⟩ := hsurj e
  refine ⟨finProdFinEquiv (r,i),?_⟩
  change ((finProdFinEquiv.symm (finProdFinEquiv (r,i))).1,
    C₂.edge (finProdFinEquiv.symm (finProdFinEquiv (r,i))).2) = (r,e)
  simp only [Equiv.symm_apply_apply,hi]

theorem scalarTensorCode_direction_false (hin : ∀ e, C₂.direction e = false) :
    ∀ e, (scalarTensorCode B outer inner source sink C₁ C₂
      houterEdge houterDirection hinnerEdge).direction e = false := by
  intro e
  change C₂.direction (finProdFinEquiv.symm e).2 = false
  exact hin _

/-- An actual finite block code on the tensor, with one block launched each round. -/
noncomputable def tensorPipeline (blocks : ℕ) :
    CausalIntegralCode (tensorGraph B outer inner)
      (fun p : Fin blocks × (Fin B.nLeft × I) => Sum.inl (p.2.1,source p.2.2))
      (fun p : Fin blocks × (Fin B.nLeft × I) => Sum.inl (p.2.1,sink p.2.2))
      (blocks + T₁*T₂) :=
  (scalarTensorCode B outer inner source sink C₁ C₂ houterEdge houterDirection hinnerEdge).pipeline
    (scalarTensorCode_edge_injective B outer inner source sink C₁ C₂
      houterEdge houterDirection hinnerEdge) blocks

end Preservation

#print axioms scalarTensorCode
#print axioms scalarTensorCode_edge_bijective
#print axioms tensorPipeline

end LiLi.Generalizations.BGS
