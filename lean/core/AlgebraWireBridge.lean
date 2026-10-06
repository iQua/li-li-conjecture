import Algebra
import WireNetwork
import Mathlib.Data.List.OfFn

/-!
# Concrete CNOT execution agrees with the algebraic matrix convention

No transfer identity is a hypothesis of `circuit_matrix_semantics`: it is proved
by induction from the actual `Circuit.step` and `Circuit.state` definitions.
This bridge does not compile an original network protocol into the reversible
workspace map `U`, injection `J`, or decoder `L`.
-/

namespace LiLi.AlgebraWireBridge

open LiLi.Algebra LiLi.WireNetwork

variable {N M : ℕ} (C : Circuit N M)

def gateMatrix (q : Fin M) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  additionMatrix (C.control q) (C.target q) 1

def matrixWord : List (Matrix (Fin N) (Fin N) (ZMod 2)) :=
  List.ofFn (gateMatrix C)

/-- The exact CNOT semantics, with every input coordinate arbitrary. -/
theorem gateMatrix_mulVec (q : Fin M) (x : Fin N → ZMod 2) :
    (gateMatrix C q).mulVec x = C.step q x := by
  simpa only [gateMatrix, Circuit.step, one_mul] using
    (additionMatrix_mulVec (C.control q) (C.target q) (1 : ZMod 2) x)

/-- Every actual execution prefix agrees with its chronological matrix word. -/
theorem circuit_prefix_matrix_semantics (x : Fin N → ZMod 2) (n : ℕ) (hn : n ≤ M) :
    (chronologicalProduct ((matrixWord C).take n)).mulVec x = C.state x n := by
  induction n with
  | zero => simp [Circuit.state]
  | succ n ih =>
      have hnM : n < M := by omega
      have hlen : n < (matrixWord C).length := by simpa [matrixWord] using hnM
      rw [List.take_succ_eq_append_getElem hlen, chronologicalProduct_append]
      simp only [chronologicalProduct_cons, chronologicalProduct_nil, one_mul,
        ← Matrix.mulVec_mulVec]
      rw [ih (by omega), C.state_gate x ⟨n, hnM⟩]
      simpa only [matrixWord, List.getElem_ofFn] using
        (gateMatrix_mulVec C ⟨n, hnM⟩ (C.state x n))

/-- Complete concrete circuit execution, without an assumed `hRealizes` bridge. -/
theorem circuit_matrix_semantics (x : Fin N → ZMod 2) :
    (chronologicalProduct (matrixWord C)).mulVec x = C.state x M := by
  have h := circuit_prefix_matrix_semantics C x M le_rfl
  have hl : (matrixWord C).length ≤ M := by simp [matrixWord]
  rw [List.take_of_length_le hl] at h
  exact h

/-- The final circuit register has the matrix-word value. -/
theorem circuit_output_matrix_semantics (x : Fin N → ZMod 2) (r : Fin N) :
    (chronologicalProduct (matrixWord C)).mulVec x r = C.state x M r := by
  exact congrFun (circuit_matrix_semantics C x) r

/-- The actual final wire segment delivers the matrix-word value. -/
theorem sink_value_eq_matrix (x : Fin N → ZMod 2) (r : Fin N) :
    C.wireValue x ⟨r, ⟨(C.uses r).card, by omega⟩⟩ =
      (chronologicalProduct (matrixWord C)).mulVec x r := by
  rw [C.sink_value, circuit_matrix_semantics]

/-- A concrete circuit with reversed gate order and exchanged endpoints. -/
def transposedCircuit : Circuit N M where
  control q := C.target q.rev
  target q := C.control q.rev
  distinct q := (C.distinct q.rev).symm

theorem transposed_gateMatrix (q : Fin M) :
    gateMatrix (transposedCircuit C) q = (gateMatrix C q.rev).transpose := by
  simp [gateMatrix, transposedCircuit, additionMatrix_transpose]

theorem ofFn_finRev {A : Type*} (f : Fin M → A) :
    List.ofFn (fun q => f q.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

theorem transposed_matrixWord :
    matrixWord (transposedCircuit C) = transposeCircuit (matrixWord C) := by
  have hGate : gateMatrix (transposedCircuit C) =
      fun q => (gateMatrix C q.rev).transpose := funext (transposed_gateMatrix C)
  simp only [matrixWord, hGate, transposeCircuit]
  rw [List.map_reverse, List.map_ofFn]
  exact ofFn_finRev (fun q => (gateMatrix C q).transpose)

/-- Reversal/transposition is established on the actual `Circuit` arrays. -/
theorem transposed_circuit_matrix_semantics (x : Fin N → ZMod 2) :
    (transposedCircuit C).state x M =
      (chronologicalProduct (matrixWord C)).transpose.mulVec x := by
  rw [← circuit_matrix_semantics, transposed_matrixWord,
    chronologicalProduct_transposeCircuit]

/-- Distinct-register binary additions are genuinely invertible on all states. -/
theorem step_involutive (q : Fin M) : Function.Involutive (C.step q) := by
  intro x
  funext r
  by_cases hr : r = C.target q
  · subst r
    simp [Circuit.step, Function.update_of_ne (C.distinct q), add_assoc,
      CharTwo.add_self_eq_zero]
  · simp [Circuit.step, Function.update_of_ne hr]

theorem gateMatrix_self_inverse (q : Fin M) : gateMatrix C q * gateMatrix C q = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [← Matrix.mulVec_mulVec, gateMatrix_mulVec, gateMatrix_mulVec, step_involutive]
  rw [Matrix.one_mulVec]

theorem chronologicalProduct_reverse_mul
    (gs : List (Matrix (Fin N) (Fin N) (ZMod 2)))
    (hInv : ∀ g ∈ gs, g * g = 1) :
    chronologicalProduct gs.reverse * chronologicalProduct gs = 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      have hg : g * g = 1 := hInv g (by simp)
      have hgs : ∀ a ∈ gs, a * a = 1 := fun a ha => hInv a (by simp [ha])
      have hi := ih hgs
      simp only [List.reverse_cons, chronologicalProduct_append, chronologicalProduct_cons,
        chronologicalProduct_nil, one_mul]
      calc
        (g * chronologicalProduct gs.reverse) * (chronologicalProduct gs * g) =
            g * (chronologicalProduct gs.reverse * chronologicalProduct gs) * g := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hi]; simp [hg]

theorem chronologicalProduct_mul_reverse
    (gs : List (Matrix (Fin N) (Fin N) (ZMod 2)))
    (hInv : ∀ g ∈ gs, g * g = 1) :
    chronologicalProduct gs * chronologicalProduct gs.reverse = 1 := by
  have hRev : ∀ g ∈ gs.reverse, g * g = 1 := by simpa using hInv
  simpa using chronologicalProduct_reverse_mul gs.reverse hRev

theorem matrixWord_self_inverse_gates :
    ∀ g ∈ matrixWord C, g * g = 1 := by
  intro g hg
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hg
  exact gateMatrix_self_inverse C q

/-- A linear equivalence constructed from the actual finite CNOT circuit.
Its inverse is the reversed chronological matrix word, proved above. -/
noncomputable def circuitLinearEquiv : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
  LinearEquiv.ofLinearMap
    (Matrix.mulVecLin (chronologicalProduct (matrixWord C)))
    (Matrix.mulVecLin (chronologicalProduct (matrixWord C).reverse))
    (by
      ext x r
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        chronologicalProduct_mul_reverse _ (matrixWord_self_inverse_gates C),
        Matrix.one_mulVec, LinearMap.id_apply])
    (by
      ext x r
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        chronologicalProduct_reverse_mul _ (matrixWord_self_inverse_gates C),
        Matrix.one_mulVec, LinearMap.id_apply])

theorem circuitLinearEquiv_apply (x : Fin N → ZMod 2) :
    circuitLinearEquiv C x = C.state x M := by
  exact circuit_matrix_semantics C x

#print axioms gateMatrix_mulVec
#print axioms circuit_prefix_matrix_semantics
#print axioms circuit_matrix_semantics
#print axioms circuit_output_matrix_semantics
#print axioms sink_value_eq_matrix
#print axioms transposed_circuit_matrix_semantics
#print axioms circuitLinearEquiv_apply

end LiLi.AlgebraWireBridge
