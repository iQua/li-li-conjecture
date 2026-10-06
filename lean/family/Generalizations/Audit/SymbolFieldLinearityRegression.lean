import Generalizations.Code.CausalSymbolCode

/-!
# Local field linearity of the actual universally interpreted protocol

Linearity is imposed on each encoder and decoder's real local arguments.
It permits arbitrary field-linear maps, not merely prime-subfield coefficients.
The universal integral code is proved to satisfy this larger class.
-/

namespace LiLi.Generalizations.Code

namespace CausalSymbolCode

variable {V E I K : Type*} [Field K] {G : LiLi.InputFamily.EdgeGraph V E}
variable {source sink : I → V} {T : ℕ}

abbrev LocalSource (C : CausalSymbolCode G source sink T K) (e : Fin C.eventCount) :=
  {i : I // source i = G.endpoint (C.edge e) (C.direction e)}

abbrev LocalPast (C : CausalSymbolCode G source sink T K) (e : Fin C.eventCount) :=
  {p : Fin C.eventCount //
    G.endpoint (C.edge p) (!(C.direction p)) = G.endpoint (C.edge e) (C.direction e) ∧
      (C.time p).val < (C.time e).val}

abbrev DecodeSource (_C : CausalSymbolCode G source sink T K) (i : I) :=
  {j : I // source j = sink i}

abbrev DecodeReceived (C : CausalSymbolCode G source sink T K) (i : I) :=
  {e : Fin C.eventCount // G.endpoint (C.edge e) (!(C.direction e)) = sink i}

/-- Both actual local functions factor through field-linear maps on their
complete local views. The graph, schedule and locality remain those of C. -/
def IsFieldLinear (C : CausalSymbolCode G source sink T K) : Prop :=
  (∀ e, ∃ f : ((LocalSource C e → K) × (LocalPast C e → K)) →ₗ[K] K,
    ∀ s p, C.encode e s p = f (s,p)) ∧
  (∀ i, ∃ f : ((DecodeSource C i → K) × (DecodeReceived C i → K)) →ₗ[K] K,
    ∀ s p, C.decode i s p = f (s,p))

end CausalSymbolCode

namespace IntegralForm

open scoped BigOperators

variable {I J K : Type*} [Fintype I] [Field K]

/-- A finite integer-weighted sum over an explicitly local subset. -/
noncomputable def conditionalLinearForm (P : I → Prop) [DecidablePred P]
    (c : I → ℤ) (pick : ∀ i, P i → J) : (J → K) →ₗ[K] K :=
  ∑ i, if h : P i then
    (c i : K) • (LinearMap.proj (pick i h) : (J → K) →ₗ[K] K) else 0

theorem conditionalLinearForm_apply (P : I → Prop) [DecidablePred P]
    (c : I → ℤ) (pick : ∀ i, P i → J) (x : J → K) :
    conditionalLinearForm P c pick x =
      ∑ i, if h : P i then c i • x (pick i h) else 0 := by
  unfold conditionalLinearForm
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [zsmul_eq_mul]

end IntegralForm

namespace CausalIntegralCode

open CausalSymbolCode IntegralForm

variable {V E I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {G : LiLi.InputFamily.EdgeGraph V E} {source sink : I → V} {T : ℕ}

/-- This proves local field linearity of the actual toSymbol interpretation,
including arbitrary characteristic. It does not reselect a graph or word. -/
theorem toSymbol_isFieldLinear (C : CausalIntegralCode G source sink T) :
    (C.toSymbol (A := K)).IsFieldLinear := by
  classical
  constructor
  · intro e
    let fs : (LocalSource (C.toSymbol (A := K)) e → K) →ₗ[K] K :=
      conditionalLinearForm
        (fun i => source i = G.endpoint (C.edge e) (C.direction e))
        (C.sourceCoeff e) (fun i h => ⟨i,h⟩)
    let fp : (LocalPast (C.toSymbol (A := K)) e → K) →ₗ[K] K :=
      conditionalLinearForm
        (fun p => G.endpoint (C.edge p) (!(C.direction p)) =
          G.endpoint (C.edge e) (C.direction e) ∧ (C.time p).val < (C.time e).val)
        (C.predecessorCoeff e) (fun p h => ⟨p,h⟩)
    refine ⟨fs.comp (LinearMap.fst K _ _) + fp.comp (LinearMap.snd K _ _), ?_⟩
    intro s p
    change C.toSymbol.encode e s p = fs s + fp p
    have hs := conditionalLinearForm_apply
      (fun i => source i = G.endpoint (C.edge e) (C.direction e))
      (C.sourceCoeff e)
      (fun i h => (⟨i,h⟩ : LocalSource (C.toSymbol (A := K)) e)) s
    have hp := conditionalLinearForm_apply
      (fun p => G.endpoint (C.edge p) (!(C.direction p)) =
        G.endpoint (C.edge e) (C.direction e) ∧ (C.time p).val < (C.time e).val)
      (C.predecessorCoeff e)
      (fun p h => (⟨p,h⟩ : LocalPast (C.toSymbol (A := K)) e)) p
    exact (congrArg₂ (fun a b : K => a + b) hs hp).symm
  · intro i
    let fs : (DecodeSource (C.toSymbol (A := K)) i → K) →ₗ[K] K :=
      conditionalLinearForm (fun j => source j = sink i)
        (C.decoderSourceCoeff i) (fun j h => ⟨j,h⟩)
    let fp : (DecodeReceived (C.toSymbol (A := K)) i → K) →ₗ[K] K :=
      conditionalLinearForm
        (fun e => G.endpoint (C.edge e) (!(C.direction e)) = sink i)
        (C.decoderEventCoeff i) (fun e h => ⟨e,h⟩)
    refine ⟨fs.comp (LinearMap.fst K _ _) + fp.comp (LinearMap.snd K _ _), ?_⟩
    intro s p
    change C.toSymbol.decode i s p = fs s + fp p
    have hs := conditionalLinearForm_apply (fun j => source j = sink i)
      (C.decoderSourceCoeff i)
      (fun j h => (⟨j,h⟩ : DecodeSource (C.toSymbol (A := K)) i)) s
    have hp := conditionalLinearForm_apply
      (fun e => G.endpoint (C.edge e) (!(C.direction e)) = sink i)
      (C.decoderEventCoeff i)
      (fun e h => (⟨e,h⟩ : DecodeReceived (C.toSymbol (A := K)) i)) p
    exact (congrArg₂ (fun a b : K => a + b) hs hp).symm

#print axioms toSymbol_isFieldLinear

end CausalIntegralCode

end LiLi.Generalizations.Code

