import Generalizations.Code.IntegralCausalCode

/-!
# Deterministic finite-alphabet causal codes with explicit local encoders

Each encoder receives only source symbols located at its sender and payloads
received there at strictly earlier times. Each decoder receives only its local
source symbols and received payloads. Timing and directions are fixed data;
one physical edge has at most one event per round, regardless of direction.

This includes nonlinear local functions and field-linear local functions with
arbitrary coefficients. It does not model randomized or input-adaptive schedules.
The alphabet need not have any algebraic structure for the code definition.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily
open scoped BigOperators

structure CausalSymbolCode {V E I : Type*} (G : EdgeGraph V E)
    (source sink : I → V) (T : ℕ) (A : Type*) where
  eventCount : ℕ
  time : Fin eventCount → Fin T
  edge : Fin eventCount → E
  direction : Fin eventCount → Bool
  payload : Fin eventCount → (I → A) → A
  encode : ∀ e : Fin eventCount,
    ({i : I // source i = G.endpoint (edge e) (direction e)} → A) →
    ({p : Fin eventCount //
      G.endpoint (edge p) (!(direction p)) = G.endpoint (edge e) (direction e) ∧
        (time p).val < (time e).val} → A) → A
  payload_equation : ∀ e x,
    payload e x = encode e (fun i => x i.val) (fun p => payload p.val x)
  decode : ∀ i : I,
    ({j : I // source j = sink i} → A) →
    ({e : Fin eventCount // G.endpoint (edge e) (!(direction e)) = sink i} → A) → A
  exact_decoder : ∀ i x,
    decode i (fun j => x j.val) (fun e => payload e.val x) = x i
  shared : Function.Injective (fun e => (time e, edge e))

namespace CausalSymbolCode

variable {V E I A : Type*} {G : EdgeGraph V E}
variable {source sink : I → V} {T : ℕ}
variable (C : CausalSymbolCode G source sink T A)

/-- Equality of actual local views forces equality of the sent symbol. -/
theorem payload_congr (e : Fin C.eventCount) (x y : I → A)
    (hs : ∀ i, source i = G.endpoint (C.edge e) (C.direction e) → x i = y i)
    (hp : ∀ p, G.endpoint (C.edge p) (!(C.direction p)) =
        G.endpoint (C.edge e) (C.direction e) →
      (C.time p).val < (C.time e).val → C.payload p x = C.payload p y) :
    C.payload e x = C.payload e y := by
  rw [C.payload_equation e x, C.payload_equation e y]
  congr 1
  · funext i
    exact hs i.val i.property
  · funext p
    exact hp p.val p.property.1 p.property.2

/-- Exact local decoding gives the corresponding outside-view test. -/
theorem decoded_input_eq (i : I) (x y : I → A)
    (hs : ∀ j, source j = sink i → x j = y j)
    (hp : ∀ e, G.endpoint (C.edge e) (!(C.direction e)) = sink i →
      C.payload e x = C.payload e y) : x i = y i := by
  calc
    x i = C.decode i (fun j => x j.val) (fun e => C.payload e.val x) :=
      (C.exact_decoder i x).symm
    _ = C.decode i (fun j => y j.val) (fun e => C.payload e.val y) := by
      congr 1
      · funext j
        exact hs j.val j.property
      · funext e
        exact hp e.val e.property
    _ = y i := C.exact_decoder i y

end CausalSymbolCode

namespace CausalIntegralCode

variable {V E I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
variable {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}

/-- Explicit realization in the unrestricted deterministic local-function model.
The local function arguments contain no remote source or future payload slots. -/
noncomputable def toSymbol (C : CausalIntegralCode G source sink T) :
    CausalSymbolCode G source sink T A := by
  classical
  refine {
    eventCount := C.eventCount
    time := C.time
    edge := C.edge
    direction := C.direction
    payload := C.value
    encode := fun e localSource localPast =>
      (∑ i, if h : source i = G.endpoint (C.edge e) (C.direction e)
        then C.sourceCoeff e i • localSource ⟨i,h⟩ else 0) +
      ∑ p, if h : G.endpoint (C.edge p) (!(C.direction p)) =
          G.endpoint (C.edge e) (C.direction e) ∧
          (C.time p).val < (C.time e).val
        then C.predecessorCoeff e p • localPast ⟨p,h⟩ else 0
    payload_equation := ?_
    decode := fun i localSource localReceived =>
      (∑ j, if h : source j = sink i
        then C.decoderSourceCoeff i j • localSource ⟨j,h⟩ else 0) +
      ∑ e, if h : G.endpoint (C.edge e) (!(C.direction e)) = sink i
        then C.decoderEventCoeff i e • localReceived ⟨e,h⟩ else 0
    exact_decoder := ?_
    shared := C.shared
  }
  · intro e x
    rw [C.value_equation e x]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hc : C.sourceCoeff e i = 0
      · simp [hc]
      · simp [C.source_local e i hc]
    · apply Finset.sum_congr rfl
      intro p _
      by_cases hc : C.predecessorCoeff e p = 0
      · simp [hc]
      · simp [C.predecessor_local e p hc]
  · intro i x
    rw [← C.exact_decoder i x]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hc : C.decoderSourceCoeff i j = 0
      · simp [hc]
      · simp [C.decoder_source_local i j hc]
    · apply Finset.sum_congr rfl
      intro e _
      by_cases hc : C.decoderEventCoeff i e = 0
      · simp [hc]
      · simp [C.decoder_event_local i e hc]

@[simp] theorem toSymbol_payload (C : CausalIntegralCode G source sink T)
    (e : Fin C.eventCount) (x : I → A) :
    C.toSymbol.payload e x = C.value e x := rfl

#print axioms toSymbol

end CausalIntegralCode

end LiLi.Generalizations.Code

