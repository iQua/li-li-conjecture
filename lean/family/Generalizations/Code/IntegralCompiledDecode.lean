import Generalizations.Code.IntegralLiftCircuit
import Generalizations.Code.IntegralPhaseBridge
import Generalizations.Code.SplitPipeline

/-! The actual signed compiler discharges the splitter's integer-row decoding premise. -/
namespace LiLi.Generalizations.Code.IntegralCircuit
open LiLi.WireNetwork
variable {N M : ℕ} (C : Circuit N M) (coefficient : Fin M → ℤ)

/-- Integer circuit execution commutes with coordinate evaluation, including dirty workspace. -/
theorem state_apply {J : Type*} (x : Fin N → J → ℤ) (n : ℕ) (r : Fin N) (j : J) :
    state C coefficient x n r j = state C coefficient (fun i => x i j) n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [state]
    split_ifs with h
    · simp only [step]
      by_cases hr : r = C.target ⟨n,h⟩
      · subst r
        simp [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, zsmul_eq_mul, ih]
      · simp only [Function.update_of_ne hr, ih]
    · exact ih r
end LiLi.Generalizations.Code.IntegralCircuit

namespace LiLi.Generalizations.Code.IntegralPhaseBridge
open LiLi.Generalizations.Code.IntegralCodeCircuit
variable {R : Type*} [Fintype R] [DecidableEq R]

theorem circuit_decoded (gs : List (Gate R)) (p : Equiv.Perm R) (sign : R → ℤ)
    (hp : ∀ x r, sign r * Gate.execute gs x (p r) = x r)
    (x : Fin (Fintype.card R) → ℤ) (i : Fin (Fintype.card R)) :
    sign ((Fintype.equivFin R).symm i) *
      IntegralCircuit.state (circuitOfWord gs) (coefficients gs) x gs.length (encodedPerm p i) = x i := by
  let y : R → ℤ := fun r => x (Fintype.equivFin R r)
  have hx : encodeState y = x := by funext j; simp [encodeState,y]
  rw [← hx,circuit_execution]
  simpa [encodedPerm,encodeState,y] using hp y ((Fintype.equivFin R).symm i)

theorem circuit_decoded_rows (gs : List (Gate R)) (p : Equiv.Perm R) (sign : R → ℤ)
    (hp : ∀ x r, sign r * Gate.execute gs x (p r) = x r)
    (i : Fin (Fintype.card R)) :
    sign ((Fintype.equivFin R).symm i) •
      IntegralCircuit.state (circuitOfWord gs) (coefficients gs) IntegralForm.basis
        gs.length (encodedPerm p i) = IntegralForm.basis i := by
  funext j
  simp only [Pi.smul_apply, zsmul_eq_mul, IntegralCircuit.state_apply]
  exact circuit_decoded gs p sign hp (fun i => IntegralForm.basis i j) i
end LiLi.Generalizations.Code.IntegralPhaseBridge

namespace LiLi.Generalizations.Code.IntegralReduction
open LiLi.InputFamily LiLi.Generalizations.Code.IntegralCodeCircuit
open LiLi.Generalizations.Code.IntegralLiftCircuit
open LiLi.Generalizations.Code.IntegralPhaseBridge
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)

noncomputable def compiledCircuit := IntegralPhaseBridge.circuit (swapPhases C)
noncomputable def compiledPerm := encodedPerm (terminalPerm C)
noncomputable def compiledCoefficients := coefficients (word (swapPhases C))
noncomputable def compiledSign (i : Fin (Fintype.card (FullReg C))) : ℤ :=
  outputSign C ((Fintype.equivFin (FullReg C)).symm i)

theorem compiled_decode_rows (i : Fin (Fintype.card (FullReg C))) :
    compiledSign C i • IntegralCircuit.state (compiledCircuit C) (compiledCoefficients C)
      IntegralForm.basis (word (swapPhases C)).length (compiledPerm C i) = IntegralForm.basis i := by
  apply circuit_decoded_rows
  intro x r
  simpa only [word_eq_flatten,flatten_swapPhases] using swapWord_decoded C x r

#print axioms compiled_decode_rows
end LiLi.Generalizations.Code.IntegralReduction
