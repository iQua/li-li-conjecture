import Generalizations.Code.IntegralDuplexLocalKnowledge
import Generalizations.Code.IntegralSubstitution
import InputFamilyProduct

/-!
# Actual integer-code parallel placement and serial transport composition

This ports the original constructive scheduling proof to integer payload rows.
The transport argument is an actual duplex code, never a free channel oracle.
-/

namespace LiLi.Generalizations.Code.CausalIntegralDuplexCode

open LiLi.InputFamily
open scoped BigOperators

noncomputable def parallelOn {V E I L W D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalIntegralDuplexCode G source sink T) (H : EdgeGraph W D)
    (host : L → V → W) (edgeMap : L → E → D)
    (endpoint_eq : ∀ l e b, H.endpoint (edgeMap l e) b = host l (G.endpoint e b))
    (edge_injective : Function.Injective (fun le : L × E => edgeMap le.1 le.2)) :
    CausalIntegralDuplexCode H (fun li : L × I => host li.1 (source li.2))
      (fun li : L × I => host li.1 (sink li.2)) T := by
  classical
  let n := Fintype.card (L × Fin C.eventCount)
  let ε : Fin n ≃ (L × Fin C.eventCount) := (Fintype.equivFin _).symm
  let tm : Fin n → Fin T := fun e => C.time (ε e).2
  let ed : Fin n → D := fun e => edgeMap (ε e).1 (C.edge (ε e).2)
  let dr : Fin n → Bool := fun e => C.direction (ε e).2
  let src : L × I → W := fun li => host li.1 (source li.2)
  let snk : L × I → W := fun li => host li.1 (sink li.2)
  let py : Fin n → IntegralForm.Row (L × I) :=
    fun e => IntegralForm.insertCopy (ε e).1 (C.payloadRow (ε e).2)
  let rcv : Fin n → W := fun e => H.endpoint (ed e) (!(dr e))
  have run (l : L) := C.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    (host l) 0 (fun e => ε.symm (l,e)) (IntegralForm.insertCopy l)
    (by intro e; simp [tm])
    (by intro e; simp [rcv, ed, dr, endpoint_eq])
    (by intro e; simp [py])
    (by
      intro i
      simpa only [IntegralForm.insertCopy_basis] using
        IntegralKnowledge.source_known src rcv (fun e => (tm e).val) py (l,i) 0)
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    have hed : ed e = ed p := congrArg (fun z => z.2.1) h
    have hle : ((ε e).1, C.edge (ε e).2) = ((ε p).1, C.edge (ε p).2) :=
      edge_injective hed
    have hl : (ε e).1 = (ε p).1 := congrArg (fun z : L × E => z.1) hle
    have he : C.edge (ε e).2 = C.edge (ε p).2 := congrArg (fun z : L × E => z.2) hle
    have ht : C.time (ε e).2 = C.time (ε p).2 := congrArg Prod.fst h
    have hd : C.direction (ε e).2 = C.direction (ε p).2 := congrArg (fun z => z.2.2) h
    have hp : (ε e).2 = (ε p).2 := C.fullDuplexBudget (by simp [ht,he,hd])
    apply ε.injective
    exact Prod.ext hl hp
  refine CausalIntegralDuplexCode.ofLocalKnowledge H src snk T n tm ed dr py budget ?_ ?_
  · intro e
    have hh := (run (ε e).1).1 (ε e).2
    simpa [tm,ed,dr,py,rcv,endpoint_eq] using hh
  · rintro ⟨l,i⟩
    have hh := (run l).2 i
    simpa [rcv,snk] using hh



noncomputable def roundPacket {V E I : Type*} [Fintype I] [DecidableEq I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalIntegralDuplexCode G source sink T) (t : Fin T) (ed : E × Bool) :
    IntegralForm.Row I := by
  classical
  exact ∑ e, if (C.time e, C.edge e, C.direction e) = (t, ed.1, ed.2)
    then C.payloadRow e else 0

theorem roundPacket_event {V E I : Type*} [Fintype I] [DecidableEq I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalIntegralDuplexCode G source sink T) (e : Fin C.eventCount) :
    C.roundPacket (C.time e) (C.edge e, C.direction e) = C.payloadRow e := by
  classical
  unfold roundPacket
  rw [Finset.sum_eq_single e]
  · simp
  · intro p _ hne
    have hp : (C.time p, C.edge p, C.direction p) ≠
        (C.time e, C.edge e, C.direction e) := by
      intro h
      exact hne (C.fullDuplexBudget h)
    simp [hp]
  · simp

theorem roundPacket_known {V E I : Type*} [Fintype I] [DecidableEq I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalIntegralDuplexCode G source sink T) (t : Fin T)
    (K : V → Submodule ℤ (IntegralForm.Row I))
    (hk : ∀ e, C.time e = t → C.payloadRow e ∈ K (G.endpoint (C.edge e) (C.direction e)))
    (ed : E × Bool) : C.roundPacket t ed ∈ K (G.endpoint ed.1 ed.2) := by
  classical
  apply Submodule.sum_mem
  intro e _
  split_ifs with h
  · have ht : C.time e = t := congrArg Prod.fst h
    have he : C.edge e = ed.1 := congrArg (fun z => z.2.1) h
    have hd : C.direction e = ed.2 := congrArg (fun z => z.2.2) h
    simpa [he,hd] using hk e ht
  · exact Submodule.zero_mem _

/-- Repeatedly run an actual exact transport code for every directed outer
channel. This constructs the complete simulated causal code, including the
pre-phase history induction, all-input correctness, and physical edge budget.
The transport code is an explicit `CausalIntegralDuplexCode`, not an assumed transfer
function or an uncharged communication primitive. -/
noncomputable def composeThrough {V E I W D : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (outer : CausalIntegralDuplexCode G source sink T) (H : EdgeGraph W D)
    (host : V → W) (S : ℕ)
    (transport : CausalIntegralDuplexCode H
      (fun ed : E × Bool => host (G.endpoint ed.1 ed.2))
      (fun ed : E × Bool => host (G.endpoint ed.1 (!ed.2))) S) :
    CausalIntegralDuplexCode H (host ∘ source) (host ∘ sink) (T * S) := by
  classical
  let n := Fintype.card (Fin T × Fin transport.eventCount)
  let ε : Fin n ≃ (Fin T × Fin transport.eventCount) := (Fintype.equivFin _).symm
  let tm : Fin n → Fin (T * S) :=
    fun e => finProdFinEquiv ((ε e).1, transport.time (ε e).2)
  let ed : Fin n → D := fun e => transport.edge (ε e).2
  let dr : Fin n → Bool := fun e => transport.direction (ε e).2
  let P : Fin T → IntegralForm.Row (E × Bool) →ₗ[ℤ] IntegralForm.Row I :=
    fun t => IntegralForm.substitute (outer.roundPacket t)
  let py : Fin n → IntegralForm.Row I :=
    fun e => P (ε e).1 (transport.payloadRow (ε e).2)
  let rcv : Fin n → W := fun e => H.endpoint (ed e) (!(dr e))
  let K : W → ℕ → Submodule ℤ (IntegralForm.Row I) :=
    IntegralKnowledge.known (host ∘ source) rcv (fun e => (tm e).val) py
  have run (t : Fin T) (hk : ∀ c, outer.roundPacket t c ∈
      K (host (G.endpoint c.1 c.2)) (t.val * S)) :=
    transport.placed_subroutine_correct (host ∘ source) rcv (fun e => (tm e).val) py
      id (t.val * S) (fun e => ε.symm (t,e)) (P t)
      (by intro e; simp [tm, finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
      (by intro e; simp [rcv,ed,dr])
      (by intro e; simp [py])
      (by intro c; simpa only [P, IntegralForm.substitute_basis, K, id_eq] using hk c)
  have packetKnown (t : Fin T)
      (hist : ∀ e, (outer.time e).val < t.val → outer.payloadRow e ∈
        K (host (G.endpoint (outer.edge e) (!(outer.direction e)))) (t.val * S)) :
      ∀ c, outer.roundPacket t c ∈ K (host (G.endpoint c.1 c.2)) (t.val * S) := by
    apply outer.roundPacket_known t (fun v => K (host v) (t.val * S))
    intro e he
    have hh := outer.substituted_payload_mem (LinearMap.id : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row I)
      (K (host (G.endpoint (outer.edge e) (outer.direction e))) (t.val * S)) e
    apply hh
    · intro i hi
      have hs := IntegralKnowledge.source_known (host ∘ source) rcv (fun e => (tm e).val) py i (t.val * S)
      simpa [K, Function.comp_def, outer.source_local e i hi] using hs
    · intro p hp
      obtain ⟨hloc, htime⟩ := outer.predecessor_local e p hp
      rw [he] at htime
      simpa [hloc] using hist p htime
  have history : ∀ t : ℕ, t ≤ T → ∀ e, (outer.time e).val < t →
      outer.payloadRow e ∈ K (host (G.endpoint (outer.edge e) (!(outer.direction e)))) (t * S) := by
    intro t
    induction t with
    | zero => intro _ e he; omega
    | succ t ih =>
        intro ht e he
        have ht' : t < T := by omega
        let tf : Fin T := ⟨t,ht'⟩
        have hist := ih (by omega)
        by_cases hearly : (outer.time e).val < t
        · exact IntegralKnowledge.mono _ _ _ _ _ (Nat.mul_le_mul_right S (by omega)) (hist e hearly)
        · have heq : outer.time e = tf := by apply Fin.ext; simp [tf]; omega
          have hh := (run tf (packetKnown tf hist)).2 (outer.edge e, outer.direction e)
          change P tf (IntegralForm.basis (outer.edge e, outer.direction e)) ∈
            K (host (G.endpoint (outer.edge e) (!(outer.direction e)))) (t * S + S) at hh
          simp only [P, IntegralForm.substitute_basis] at hh
          rw [← heq, outer.roundPacket_event] at hh
          simpa [Nat.succ_mul] using hh
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    have ht := finProdFinEquiv.injective (congrArg Prod.fst h)
    have ht₁ : (ε e).1 = (ε p).1 := congrArg (fun z : Fin T × Fin S => z.1) ht
    have ht₂ : transport.time (ε e).2 = transport.time (ε p).2 := congrArg (fun z : Fin T × Fin S => z.2) ht
    have he : transport.edge (ε e).2 = transport.edge (ε p).2 := congrArg (fun z => z.2.1) h
    have hd : transport.direction (ε e).2 = transport.direction (ε p).2 := congrArg (fun z => z.2.2) h
    have hp := transport.fullDuplexBudget (show
      (transport.time (ε e).2, transport.edge (ε e).2, transport.direction (ε e).2) =
      (transport.time (ε p).2, transport.edge (ε p).2, transport.direction (ε p).2) by simp [ht₂,he,hd])
    exact ε.injective (Prod.ext ht₁ hp)
  refine CausalIntegralDuplexCode.ofLocalKnowledge H (host ∘ source) (host ∘ sink)
    (T * S) n tm ed dr py budget ?_ ?_
  · intro e
    have hh := (run (ε e).1 (packetKnown (ε e).1
      (history (ε e).1.val (Nat.le_of_lt (ε e).1.isLt)))).1 (ε e).2
    simpa [tm,ed,dr,py,rcv,K,finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hh
  · intro i
    have hh := outer.substituted_decoder_mem (LinearMap.id : IntegralForm.Row I →ₗ[ℤ] IntegralForm.Row I)
      (K (host (sink i)) (T * S)) i
    apply hh
    · intro j hj
      have hs := IntegralKnowledge.source_known (host ∘ source) rcv (fun e => (tm e).val) py j (T * S)
      simpa [K, Function.comp_def, outer.decoder_source_local i j hj] using hs
    · intro e he
      simpa [outer.decoder_event_local i e he] using history T le_rfl e (outer.time e).isLt

#print axioms parallelOn
#print axioms composeThrough

end LiLi.Generalizations.Code.CausalIntegralDuplexCode
