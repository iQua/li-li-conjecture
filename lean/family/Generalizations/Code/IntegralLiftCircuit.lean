import Generalizations.Code.IntegralGateWords
import Generalizations.Algebra.SignedShear

/-!
# An explicit all-coordinate reversible integer-transvection lift

Every word in this file is a finite list of distinct-register integer-transvection gates.
The source protocol is compiled first; injection and decoding are also
expanded into gates. Matrix transpose is applied to actual reversed gate lists.
-/

namespace LiLi.Generalizations.Code.IntegralLiftCircuit

open LiLi.Algebra LiLi.Generalizations.Code.IntegralCodeCircuit

section GateWords
variable {R : Type*} [DecidableEq R]

abbrev transposeGate (g : Gate R) : Gate R := Gate.swap g

def transposeWord (gs : List (Gate R)) : List (Gate R) := gs.reverse.map transposeGate

variable [Fintype R]

def gateMatrix (g : Gate R) : Matrix R R Scalar := additionMatrix g.control g.target g.coefficient

def wordMatrix (gs : List (Gate R)) : Matrix R R Scalar :=
  chronologicalProduct (gs.map gateMatrix)

theorem gateMatrix_apply (g : Gate R) (x : R → Scalar) :
    (gateMatrix g).mulVec x = g.apply x := by
  simpa only [gateMatrix, Gate.apply, Int.cast_id] using
    (additionMatrix_mulVec g.control g.target g.coefficient x)

theorem wordMatrix_apply (gs : List (Gate R)) (x : R → Scalar) :
    (wordMatrix gs).mulVec x = Gate.execute gs x := by
  induction gs generalizing x with
  | nil => simp [wordMatrix]
  | cons g gs ih =>
      simp only [wordMatrix, List.map_cons, chronologicalProduct_cons, ← Matrix.mulVec_mulVec,
        gateMatrix_apply, Gate.execute_cons]
      exact ih _

theorem wordMatrix_transposeWord (gs : List (Gate R)) :
    wordMatrix (transposeWord gs) = (wordMatrix gs).transpose := by
  have h : (transposeWord gs).map gateMatrix = transposeCircuit (gs.map gateMatrix) := by
    simp only [transposeWord, transposeCircuit, List.map_map, List.map_reverse]
    congr 2
    funext g
    simp [gateMatrix, transposeGate, Gate.swap, additionMatrix_transpose]
  rw [wordMatrix, h, chronologicalProduct_transposeCircuit]
  rfl

end GateWords

section FullLift
open LiLi.InputFamily (EdgeGraph)
open LiLi.Generalizations.Code.IntegralCodeAlgebra

variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)

abbrev FullReg := Coord (Reg C) I
abbrev wreg (r : Reg C) : FullReg C := Sum.inl r
abbrev sreg (i : I) : FullReg C := Sum.inr (Sum.inl i)
abbrev treg (i : I) : FullReg C := Sum.inr (Sum.inr i)

def fullHost : FullReg C → V
  | Sum.inl r => host C r
  | Sum.inr (Sum.inl i) => source i
  | Sum.inr (Sum.inr i) => sink i

def embedGate (g : Gate (Reg C)) : Gate (FullReg C) :=
  ⟨wreg C g.control, wreg C g.target, g.coefficient, fun h => g.distinct (Sum.inl_injective h)⟩

theorem apply_embedGate (g : Gate (Reg C)) (z : Workspace C) (s t : I → Scalar) :
    (embedGate C g).apply (packState (z, s, t)) = packState (g.apply z, s, t) := by
  funext r
  rcases r with r | (i | i)
  · by_cases h : r = g.target
    · subst r
      simp [embedGate, Gate.apply, wreg, packState]
    · simp [embedGate, Gate.apply, wreg, packState, Function.update_of_ne h,
        Function.update_of_ne (show Sum.inl r ≠ Sum.inl g.target from by simpa)]
  · simp [embedGate, Gate.apply, wreg, packState]
  · simp [embedGate, Gate.apply, wreg, packState]

theorem execute_embedGates (gs : List (Gate (Reg C))) (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (gs.map (embedGate C)) (packState (z, s, t)) =
      packState (Gate.execute gs z, s, t) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, Gate.execute_cons, apply_embedGate]
      exact ih _

noncomputable def workspaceGates : List (Gate (FullReg C)) :=
  (allGates C T).map (embedGate C)

theorem execute_workspaceGates (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (workspaceGates C) (packState (z, s, t)) = packState (U C z, s, t) := by
  rw [workspaceGates, execute_embedGates, execute_allGates]
  rfl

noncomputable def injectionGates : List (Gate (FullReg C)) :=
  batchRows (fun i => wreg C (proxy C i)) (fun i (_ : Unit) => sreg C i)
    (by intro i k j; simp [sreg, wreg])
    (fun _ (_ : Unit) => 1) [()] Finset.univ.toList

def decoderCoeff (i : I) : FormIndex C → Scalar
  | Sum.inl j => C.decoderSourceCoeff i j
  | Sum.inr e => C.decoderEventCoeff i e

noncomputable def decoderGates : List (Gate (FullReg C)) :=
  batchRows (treg C) (fun _ k => wreg C (formRegister C k))
    (by intro i k j; simp [wreg, treg])
    (decoderCoeff C) Finset.univ.toList Finset.univ.toList

theorem injectionGates_local {g : Gate (FullReg C)} (hg : g ∈ injectionGates C) :
    fullHost C g.control = fullHost C g.target := by
  obtain ⟨i, _, k, _, _, hc, ht⟩ := mem_batchRows _ _ _ _ _ hg
  rw [hc, ht]
  rfl

theorem decoderGates_local {g : Gate (FullReg C)} (hg : g ∈ decoderGates C) :
    fullHost C g.control = fullHost C g.target := by
  obtain ⟨i, _, k, _, hcoeff, hc, ht⟩ := mem_batchRows _ _ _ _ _ hg
  rw [hc, ht]
  cases k with
  | inl j => exact decoder_proxy_local C i j hcoeff
  | inr e => exact decoder_receiver_local C i e hcoeff

theorem execute_injectionGates (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (injectionGates C) (packState (z, s, t)) =
      packState (inject (J C) (z, s, t)) := by
  funext r
  rw [injectionGates, execute_batchRows]
  simp only [sum_list_univ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul]
  rcases r with (i | (e | e)) | (i | i) <;>
    simp [wreg, proxy, packState, inject, J]

theorem execute_decoderGates (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (decoderGates C) (packState (z, s, t)) =
      packState (decode (L C) (z, s, t)) := by
  funext r
  rw [decoderGates, execute_batchRows]
  simp only [sum_list_univ]
  rcases r with r | (i | i)
  · simp [treg, packState, decode]
  · simp [treg, packState, decode]
  · simp only [treg, Sum.inr.injEq]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_univ, decoderCoeff, Fintype.sum_sum_type, formRegister,
      packState, decode, L_apply]

theorem execute_reverse_workspaceGates (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (inverseWord (workspaceGates C)) (packState (z, s, t)) =
      packState ((U C).symm z, s, t) := by
  have h := execute_inverse (workspaceGates C) (packState ((U C).symm z, s, t))
  rw [execute_workspaceGates, (U C).apply_symm_apply] at h
  exact h

theorem execute_reverse_injectionGates (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (inverseWord (injectionGates C)) (packState (z, s, t)) =
      packState (injectInv (J C) (z, s, t)) := by
  have h := execute_inverse (injectionGates C) (packState (z - J C s, s, t))
  rw [execute_injectionGates] at h
  simpa only [inject, injectInv, sub_add_cancel] using h

theorem execute_reverse_decoderGates (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (inverseWord (decoderGates C)) (packState (z, s, t)) =
      packState (decodeInv (L C) (z, s, t)) := by
  have h := execute_inverse (decoderGates C) (packState (z, s, t - L C z))
  rw [execute_decoderGates] at h
  simpa only [decode, decodeInv, sub_add_cancel] using h

/-- All eight chronological blocks are concrete elementary-gate lists. -/
noncomputable def forwardWord : List (Gate (FullReg C)) :=
  inverseWord (workspaceGates C) ++ injectionGates C ++ workspaceGates C ++
    decoderGates C ++ inverseWord (workspaceGates C) ++ inverseWord (injectionGates C) ++
    workspaceGates C ++ inverseWord (decoderGates C)

theorem execute_forwardWord (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (forwardWord C) (packState (z, s, t)) =
      packState (LiLi.Algebra.commutator (U C) (J C) (L C) (z, s, t)) := by
  simp only [forwardWord, Gate.execute_append,
    execute_reverse_workspaceGates, execute_injectionGates, inject,
    execute_workspaceGates, execute_decoderGates, decode,
    execute_reverse_injectionGates, injectInv, execute_reverse_decoderGates, decodeInv,
    LiLi.Algebra.commutator, conjugatedInjection, conjugatedInjectionInv, workspace]

/-- No representation premise and no `L U J = I` premise remain in this theorem. -/
theorem forwardWord_correct (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (forwardWord C) (packState (z, s, t)) = packState (z, s, t + s) := by
  rw [execute_forwardWord, code_dirty_workspace_shear]

theorem forwardWord_full (x : FullReg C → Scalar) :
    Gate.execute (forwardWord C) x = packState (forwardShear (unpackState x)) := by
  have h := forwardWord_correct C (unpackState x).1 (unpackState x).2.1 (unpackState x).2.2
  simpa only [Prod.eta, packState_unpackState, forwardShear] using h

theorem forwardWord_matrix : wordMatrix (forwardWord C) = forwardShearMatrix := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [wordMatrix_apply, forwardWord_full, forwardShearMatrix_mulVec]

theorem transpose_forwardWord_correct (x : FullReg C → Scalar) :
    Gate.execute (transposeWord (forwardWord C)) x =
      packState (reverseShear (unpackState x)) := by
  rw [← wordMatrix_apply, wordMatrix_transposeWord, forwardWord_matrix,
    forwardShearMatrix_transpose, reverseShearMatrix_mulVec]

theorem inverse_transpose_forwardWord_correct (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (inverseWord (transposeWord (forwardWord C))) (packState (z,s,t)) =
      packState (z,s-t,t) := by
  have h := execute_inverse (transposeWord (forwardWord C)) (packState (z,s-t,t))
  rw [transpose_forwardWord_correct, unpackState_packState] at h
  simpa only [reverseShear, sub_add_cancel] using h

noncomputable def swapWord : List (Gate (FullReg C)) :=
  forwardWord C ++ inverseWord (transposeWord (forwardWord C)) ++ forwardWord C

/-- The actual finite compiled integer-transvection circuit signed-swaps logical banks and fixes every
arbitrary workspace coordinate. All input integer coordinates, including workspace, are arguments. -/
theorem swapWord_correct (z : Workspace C) (s t : I → Scalar) :
    Gate.execute (swapWord C) (packState (z, s, t)) = packState (z, -t, s) := by
  simp only [swapWord, Gate.execute_append, forwardWord_correct,
    inverse_transpose_forwardWord_correct]
  congr 1
  ext i <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] <;> abel

def terminalPerm : Equiv.Perm (FullReg C) :=
  Equiv.sumCongr (Equiv.refl (Reg C)) (Equiv.sumComm I I)

theorem swapWord_full (x : FullReg C → Scalar) :
    Gate.execute (swapWord C) x =
      packState ((unpackState x).1, -(unpackState x).2.2, (unpackState x).2.1) := by
  have h := swapWord_correct C (unpackState x).1 (unpackState x).2.1 (unpackState x).2.2
  simpa only [Prod.eta, packState_unpackState] using h

/-- The sign is decoded locally; the underlying terminal permutation is unchanged. -/
def outputSign : FullReg C → ℤ
  | Sum.inr (Sum.inr _) => -1
  | _ => 1

theorem swapWord_decoded (x : FullReg C → ℤ) (r : FullReg C) :
    outputSign C r * Gate.execute (swapWord C) x (terminalPerm C r) = x r := by
  rw [swapWord_full]
  rcases r with w | (s | t) <;> simp [outputSign,terminalPerm,packState,unpackState]

/-- Lift each phase without losing its individual original physical-edge labels. -/
def embedPhase : Phase (Reg C) E → Phase (FullReg C) E
  | .local gs => .local (gs.map (embedGate C))
  | .cross gs => .cross (gs.map fun p => (embedGate C p.1, p.2))

theorem embedPhase_gates (p : Phase (Reg C) E) :
    (embedPhase C p).gates = p.gates.map (embedGate C) := by
  cases p <;> simp [embedPhase, Phase.gates, List.map_map, Function.comp_def]

theorem embedPhase_count (p : Phase (Reg C) E) :
    (embedPhase C p).crossCount = p.crossCount := by
  cases p <;> rfl

theorem embedPhase_valid (p : Phase (Reg C) E)
    (h : p.Valid (host C) G.endpoint) :
    (embedPhase C p).Valid (fullHost C) G.endpoint := by
  cases p with
  | «local» gs =>
      intro g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact h a ha
  | cross gs =>
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        exact h.1 a ha
      · rw [List.pairwise_map]
        apply h.2.1.imp
        intro a b hab
        simpa [Phase.DisjointGates, embedGate, wreg] using hab
      · simpa [List.map_map, Function.comp_def] using h.2.2

theorem flatten_embedPhases (ps : List (Phase (Reg C) E)) :
    flattenPhases (ps.map (embedPhase C)) = (flattenPhases ps).map (embedGate C) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, flattenPhases, List.flatten_cons, List.map_append,
        embedPhase_gates] at *
      rw [ih]

noncomputable def workspacePhases : List (Phase (FullReg C) E) :=
  (phases C T).map (embedPhase C)

theorem flatten_workspacePhases : flattenPhases (workspacePhases C) = workspaceGates C := by
  rw [workspacePhases, flatten_embedPhases, flatten_phases]
  rfl

theorem count_workspacePhases : countCrossPhases (workspacePhases C) = T := by
  simp only [workspacePhases, countCrossPhases, List.map_map]
  have h : Phase.crossCount ∘ embedPhase C = Phase.crossCount := funext (embedPhase_count C)
  rw [h]
  exact count_phases C T

theorem workspacePhases_valid :
    ∀ p ∈ workspacePhases C, p.Valid (fullHost C) G.endpoint := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact embedPhase_valid C q (phases_valid C T q hq)

theorem flattenPhases_append {R E : Type*} (ps qs : List (Phase R E)) :
    flattenPhases (ps ++ qs) = flattenPhases ps ++ flattenPhases qs := by
  simp [flattenPhases]

theorem countCrossPhases_append {R E : Type*} (ps qs : List (Phase R E)) :
    countCrossPhases (ps ++ qs) = countCrossPhases ps + countCrossPhases qs := by
  simp [countCrossPhases]

theorem flatten_local_singleton {R E : Type*} (gs : List (Gate R)) :
    flattenPhases [(Phase.local gs : Phase R E)] = gs := by
  simp [flattenPhases, Phase.gates]

theorem count_local_singleton {R E : Type*} (gs : List (Gate R)) :
    countCrossPhases [(Phase.local gs : Phase R E)] = 0 := rfl

theorem valid_reversePhases {R E V : Type*} {host : R → V} {endpoint : E → Bool → V}
    {ps : List (Phase R E)} (h : ∀ p ∈ ps, p.Valid host endpoint) :
    ∀ p ∈ reversePhases ps, p.Valid host endpoint := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Phase.valid_reverse (h q (List.mem_reverse.mp hq))

theorem valid_transposePhases {R E V : Type*} {host : R → V} {endpoint : E → Bool → V}
    {ps : List (Phase R E)} (h : ∀ p ∈ ps, p.Valid host endpoint) :
    ∀ p ∈ transposePhases ps, p.Valid host endpoint := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Phase.valid_transpose (h q (List.mem_reverse.mp hq))

noncomputable def forwardPhases : List (Phase (FullReg C) E) :=
  inversePhases (workspacePhases C) ++ [.local (injectionGates C)] ++ workspacePhases C ++
  [.local (decoderGates C)] ++ inversePhases (workspacePhases C) ++
  inversePhases [.local (injectionGates C)] ++ workspacePhases C ++
  inversePhases [.local (decoderGates C)]

theorem flatten_forwardPhases : flattenPhases (forwardPhases C) = forwardWord C := by
  simp only [forwardPhases, flattenPhases_append, flatten_inversePhases,
    flatten_workspacePhases, flatten_local_singleton, forwardWord]

theorem count_forwardPhases : countCrossPhases (forwardPhases C) = 4 * T := by
  simp only [forwardPhases, countCrossPhases_append, count_inversePhases,
    count_workspacePhases, count_local_singleton]
  omega

theorem forwardPhases_valid :
    ∀ p ∈ forwardPhases C, p.Valid (fullHost C) G.endpoint := by
  have hu := workspacePhases_valid C
  have hv : ∀ p ∈ [(Phase.local (injectionGates C) : Phase (FullReg C) E)],
      p.Valid (fullHost C) G.endpoint := by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact fun g hg => injectionGates_local C hg
  have hd : ∀ p ∈ [(Phase.local (decoderGates C) : Phase (FullReg C) E)],
      p.Valid (fullHost C) G.endpoint := by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact fun g hg => decoderGates_local C hg
  intro p hp
  simp only [forwardPhases, List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · exact valid_inversePhases hu p hp
  · exact hv p hp
  · exact hu p hp
  · exact hd p hp
  · exact valid_inversePhases hu p hp
  · exact valid_inversePhases hv p hp
  · exact hu p hp
  · exact valid_inversePhases hd p hp

noncomputable def swapPhases : List (Phase (FullReg C) E) :=
  forwardPhases C ++ inversePhases (transposePhases (forwardPhases C)) ++ forwardPhases C

/-- The physically annotated word is exactly the word whose permutation was proved. -/
theorem flatten_swapPhases : flattenPhases (swapPhases C) = swapWord C := by
  simp only [swapPhases, flattenPhases_append, flatten_inversePhases, flatten_transposePhases,
    flatten_forwardPhases, swapWord, transposeWord]

/-- Exact cross-layer count, including empty retained layers, for the compiled word. -/
theorem count_swapPhases : countCrossPhases (swapPhases C) = 12 * T := by
  simp only [swapPhases, countCrossPhases_append, count_inversePhases, count_transposePhases, count_forwardPhases]
  omega

/-- Locality, distinct-register layers, and per-physical-edge layer budget are retained. -/
theorem swapPhases_valid :
    ∀ p ∈ swapPhases C, p.Valid (fullHost C) G.endpoint := by
  intro p hp
  simp only [swapPhases, List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp
  · exact forwardPhases_valid C p hp
  · exact valid_inversePhases (valid_transposePhases (forwardPhases_valid C)) p hp
  · exact forwardPhases_valid C p hp

#print axioms execute_forwardWord
#print axioms forwardWord_correct
#print axioms swapWord_correct
#print axioms swapWord_decoded
#print axioms flatten_swapPhases
#print axioms count_swapPhases
#print axioms swapPhases_valid

end FullLift

end LiLi.Generalizations.Code.IntegralLiftCircuit
