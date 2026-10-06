import Generalizations.Code.IntegralSubstitution

/-!
# A real finite pipeline for one-use-per-edge integer codes

Every block starts one round after the preceding block.  Fixed within-block
offsets are retained.  Injectivity of the original physical edge map, rather
than an assumed throughput bound, proves shared capacity for all block sizes.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily

namespace CausalIntegralCode

variable {V E I : Type*} [Fintype I] [DecidableEq I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}

noncomputable def pipeline (C : CausalIntegralCode G source sink T)
    (edge_injective : Function.Injective C.edge) (B : ℕ) :
    CausalIntegralCode G (fun p : Fin B × I => source p.2)
      (fun p : Fin B × I => sink p.2) (B+T) := by
  classical
  let n := B*C.eventCount
  let ε : Fin n ≃ (Fin B × Fin C.eventCount) := finProdFinEquiv.symm
  let tm : Fin n → Fin (B+T) := fun e =>
    ⟨(ε e).1.val + (C.time (ε e).2).val,by
      have hb := (ε e).1.isLt
      have ht := (C.time (ε e).2).isLt
      omega⟩
  let ed : Fin n → E := fun e => C.edge (ε e).2
  let dr : Fin n → Bool := fun e => C.direction (ε e).2
  let py : Fin n → IntegralForm.Row (Fin B × I) :=
    fun e => IntegralForm.insertCopy (ε e).1 (C.payloadRow (ε e).2)
  let src : Fin B × I → V := fun p => source p.2
  let snk : Fin B × I → V := fun p => sink p.2
  let rcv : Fin n → V := fun e => G.endpoint (ed e) (!(dr e))
  have run (b : Fin B) := C.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    id b.val (fun e => ε.symm (b,e)) (IntegralForm.insertCopy b)
    (by intro e; simp [tm])
    (by intro e; simp [rcv,ed,dr])
    (by intro e; simp [py])
    (by
      intro i
      simpa [src] using IntegralKnowledge.source_known src rcv (fun e => (tm e).val) py (b,i) b.val)
  have budget : Function.Injective (fun e => (tm e,ed e)) := by
    intro e p h
    have he : (ε e).2 = (ε p).2 := edge_injective (congrArg Prod.snd h)
    have ht := congrArg (fun z : Fin (B+T) × E => z.1.val) h
    have hb : (ε e).1 = (ε p).1 := by
      apply Fin.ext
      simp only [tm] at ht
      rw [he] at ht
      omega
    exact ε.injective (Prod.ext hb he)
  refine CausalIntegralCode.ofLocalKnowledge G src snk (B+T) n tm ed dr py budget ?_ ?_
  · intro e
    have hh := (run (ε e).1).1 (ε e).2
    simpa [py,tm,ed,dr] using hh
  · rintro ⟨b,i⟩
    have hh := (run b).2 i
    have ht : b.val + T ≤ B+T := by have := b.isLt; omega
    have hh' := IntegralKnowledge.mono src rcv (fun e => (tm e).val) py (sink i) ht hh
    simpa [snk] using hh'

#print axioms pipeline

end CausalIntegralCode

end LiLi.Generalizations.Code
