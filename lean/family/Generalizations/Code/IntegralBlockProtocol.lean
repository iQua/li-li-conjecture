import Generalizations.Code.IntegralCausalCode
import WireCode

/-!
# Positive finite block protocols with fixed integer code data

Micro-input coordinates are block-position/session pairs. They are grouped
into K macro-messages; they are not K*B separate routing commodities.
-/

namespace LiLi.Generalizations.Code

open LiLi.InputFamily

structure IntegralBlockProtocol {V E : Type*}
    (G : EdgeGraph V E) (K B T : ℕ) where
  sessions_pos : 0 < K
  bits_pos : 0 < B
  duration_pos : 0 < T
  sessionSource : Fin K → V
  sessionSink : Fin K → V
  terminals_injective : Function.Injective (fun p : Fin K × Bool =>
    if p.2 then sessionSink p.1 else sessionSource p.1)
  code : CausalIntegralCode G
    (fun i : Fin B × Fin K => sessionSource i.2)
    (fun i : Fin B × Fin K => sessionSink i.2) T

namespace IntegralBlockProtocol

variable {V E : Type*} {G : EdgeGraph V E} {K B T : ℕ}
variable (P : IntegralBlockProtocol G K B T)

def rate (_P : IntegralBlockProtocol G K B T) : ℚ := (B : ℚ) / T

theorem rate_pos : 0 < P.rate := by
  exact div_pos (Nat.cast_pos.mpr P.bits_pos) (Nat.cast_pos.mpr P.duration_pos)

theorem source_ne_sink (i j : Fin K) : P.sessionSource i ≠ P.sessionSink j := by
  intro h
  have hp : (i, false) = (j, true) := P.terminals_injective (by simpa using h)
  exact Bool.false_ne_true (congrArg Prod.snd hp)

noncomputable def toBinary : LiLi.WireCode.BlockProtocol G K B T where
  sessionSource := P.sessionSource
  sessionSink := P.sessionSink
  terminals_injective := P.terminals_injective
  code := P.code.toBinary
  shared := P.code.toBinary_shared

@[simp] theorem toBinary_rate : P.toBinary.rate = P.rate := rfl

#print axioms rate_pos
#print axioms source_ne_sink
#print axioms toBinary

end IntegralBlockProtocol

end LiLi.Generalizations.Code
