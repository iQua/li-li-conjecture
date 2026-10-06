import CodeCircuit
import Algebra

/-!
# An explicit all-coordinate reversible CNOT lift

Every word in this file is a finite list of distinct-register CNOT gates.
The source protocol is compiled first; injection and decoding are also
expanded into gates. Matrix transpose is applied to actual reversed gate lists.
-/

namespace LiLi.LiftCircuit

open LiLi.Algebra LiLi.CodeCircuit

section GateWords
variable {R : Type*} [DecidableEq R]

theorem gate_involutive (g : Gate R) : Function.Involutive g.apply := by
  intro x
  funext r
  by_cases hr : r = g.target
  · subst r
    simp [Gate.apply, Function.update_of_ne g.distinct, add_assoc, CharTwo.add_self_eq_zero]
  · simp [Gate.apply, Function.update_of_ne hr]

theorem execute_reverse (gs : List (Gate R)) (x : R → Bit) :
    Gate.execute gs.reverse (Gate.execute gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.reverse_cons, Gate.execute_append, Gate.execute_cons, Gate.execute_nil]
      rw [ih, gate_involutive]

theorem execute_reverse_of_equiv (gs : List (Gate R))
    (f : (R → Bit) ≃ₗ[Bit] (R → Bit))
    (h : ∀ x, Gate.execute gs x = f x) (x : R → Bit) :
    Gate.execute gs.reverse x = f.symm x := by
  calc
    Gate.execute gs.reverse x = Gate.execute gs.reverse (f (f.symm x)) := by simp
    _ = Gate.execute gs.reverse (Gate.execute gs (f.symm x)) := by rw [h]
    _ = f.symm x := execute_reverse gs _

abbrev transposeGate (g : Gate R) : Gate R := Gate.swap g

def transposeWord (gs : List (Gate R)) : List (Gate R) := gs.reverse.map transposeGate

variable [Fintype R]

def gateMatrix (g : Gate R) : Matrix R R Bit := additionMatrix g.control g.target 1

def wordMatrix (gs : List (Gate R)) : Matrix R R Bit :=
  chronologicalProduct (gs.map gateMatrix)

theorem gateMatrix_apply (g : Gate R) (x : R → Bit) :
    (gateMatrix g).mulVec x = g.apply x := by
  simpa only [gateMatrix, Gate.apply, one_mul] using
    (additionMatrix_mulVec g.control g.target (1 : Bit) x)

theorem wordMatrix_apply (gs : List (Gate R)) (x : R → Bit) :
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
open LiLi.InputFamily (EdgeGraph CausalBinaryCode)
open LiLi.CodeAlgebra

variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

abbrev FullReg := Coord (Reg C) I
abbrev wreg (r : Reg C) : FullReg C := Sum.inl r
abbrev sreg (i : I) : FullReg C := Sum.inr (Sum.inl i)
abbrev treg (i : I) : FullReg C := Sum.inr (Sum.inr i)

def fullHost : FullReg C → V
  | Sum.inl r => host C r
  | Sum.inr (Sum.inl i) => source i
  | Sum.inr (Sum.inr i) => sink i

def embedGate (g : Gate (Reg C)) : Gate (FullReg C) :=
  ⟨wreg C g.control, wreg C g.target, fun h => g.distinct (Sum.inl_injective h)⟩

theorem apply_embedGate (g : Gate (Reg C)) (z : Workspace C) (s t : I → Bit) :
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

theorem execute_embedGates (gs : List (Gate (Reg C))) (z : Workspace C) (s t : I → Bit) :
    Gate.execute (gs.map (embedGate C)) (packState (z, s, t)) =
      packState (Gate.execute gs z, s, t) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, Gate.execute_cons, apply_embedGate]
      exact ih _

noncomputable def workspaceGates : List (Gate (FullReg C)) :=
  (allGates C T).map (embedGate C)

theorem execute_workspaceGates (z : Workspace C) (s t : I → Bit) :
    Gate.execute (workspaceGates C) (packState (z, s, t)) = packState (U C z, s, t) := by
  rw [workspaceGates, execute_embedGates, execute_allGates]
  rfl

noncomputable def injectionGates : List (Gate (FullReg C)) :=
  batchRows (fun i => wreg C (proxy C i)) (fun i (_ : Unit) => sreg C i)
    (by intro i k j; simp [sreg, wreg])
    (fun _ (_ : Unit) => 1) [()] Finset.univ.toList

def decoderCoeff (i : I) : FormIndex C → Bit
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

theorem execute_injectionGates (z : Workspace C) (s t : I → Bit) :
    Gate.execute (injectionGates C) (packState (z, s, t)) =
      packState (inject (J C) (z, s, t)) := by
  funext r
  rw [injectionGates, execute_batchRows]
  simp only [sum_list_univ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul]
  rcases r with (i | (e | e)) | (i | i) <;>
    simp [wreg, proxy, packState, inject, J]

theorem execute_decoderGates (z : Workspace C) (s t : I → Bit) :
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

theorem execute_reverse_workspaceGates (z : Workspace C) (s t : I → Bit) :
    Gate.execute (workspaceGates C).reverse (packState (z, s, t)) =
      packState ((U C).symm z, s, t) := by
  have h := execute_reverse (workspaceGates C) (packState ((U C).symm z, s, t))
  rw [execute_workspaceGates, (U C).apply_symm_apply] at h
  exact h

theorem execute_reverse_injectionGates (z : Workspace C) (s t : I → Bit) :
    Gate.execute (injectionGates C).reverse (packState (z, s, t)) =
      packState (injectInv (J C) (z, s, t)) := by
  have h := execute_reverse (injectionGates C) (packState (z - J C s, s, t))
  rw [execute_injectionGates] at h
  simpa only [inject, injectInv, sub_add_cancel] using h

theorem execute_reverse_decoderGates (z : Workspace C) (s t : I → Bit) :
    Gate.execute (decoderGates C).reverse (packState (z, s, t)) =
      packState (decodeInv (L C) (z, s, t)) := by
  have h := execute_reverse (decoderGates C) (packState (z, s, t - L C z))
  rw [execute_decoderGates] at h
  simpa only [decode, decodeInv, sub_add_cancel] using h

/-- All eight chronological blocks are concrete elementary-gate lists. -/
noncomputable def forwardWord : List (Gate (FullReg C)) :=
  commutatorWord (workspaceGates C) (injectionGates C) (decoderGates C)

theorem execute_forwardWord (z : Workspace C) (s t : I → Bit) :
    Gate.execute (forwardWord C) (packState (z, s, t)) =
      packState (LiLi.Algebra.commutator (U C) (J C) (L C) (z, s, t)) := by
  simp only [forwardWord, commutatorWord, Gate.execute_append,
    execute_reverse_workspaceGates, execute_injectionGates, inject,
    execute_workspaceGates, execute_decoderGates, decode,
    execute_reverse_injectionGates, injectInv, execute_reverse_decoderGates, decodeInv,
    LiLi.Algebra.commutator, conjugatedInjection, conjugatedInjectionInv, workspace]

/-- No representation premise and no `L U J = I` premise remain in this theorem. -/
theorem forwardWord_correct (z : Workspace C) (s t : I → Bit) :
    Gate.execute (forwardWord C) (packState (z, s, t)) = packState (z, s, t + s) := by
  rw [execute_forwardWord, code_dirty_workspace_shear]

theorem forwardWord_full (x : FullReg C → Bit) :
    Gate.execute (forwardWord C) x = packState (forwardShear (unpackState x)) := by
  have h := forwardWord_correct C (unpackState x).1 (unpackState x).2.1 (unpackState x).2.2
  simpa only [Prod.eta, packState_unpackState, forwardShear] using h

theorem forwardWord_matrix : wordMatrix (forwardWord C) = forwardShearMatrix := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [wordMatrix_apply, forwardWord_full, forwardShearMatrix_mulVec]

theorem transpose_forwardWord_correct (x : FullReg C → Bit) :
    Gate.execute (transposeWord (forwardWord C)) x =
      packState (reverseShear (unpackState x)) := by
  rw [← wordMatrix_apply, wordMatrix_transposeWord, forwardWord_matrix,
    forwardShearMatrix_transpose, reverseShearMatrix_mulVec]

noncomputable def swapWord : List (Gate (FullReg C)) :=
  forwardWord C ++ transposeWord (forwardWord C) ++ forwardWord C

/-- The actual finite compiled CNOT circuit swaps logical banks and fixes every
arbitrary workspace coordinate. All input bits, including workspace, are arguments. -/
theorem swapWord_correct (z : Workspace C) (s t : I → Bit) :
    Gate.execute (swapWord C) (packState (z, s, t)) = packState (z, t, s) := by
  simp only [swapWord, Gate.execute_append, forwardWord_correct,
    transpose_forwardWord_correct, unpackState_packState, reverseShear]
  exact congrArg packState (three_shears_swap_f2 z s t)

def terminalPerm : Equiv.Perm (FullReg C) :=
  Equiv.sumCongr (Equiv.refl (Reg C)) (Equiv.sumComm I I)

theorem swapWord_full (x : FullReg C → Bit) :
    Gate.execute (swapWord C) x =
      packState ((unpackState x).1, (unpackState x).2.2, (unpackState x).2.1) := by
  have h := swapWord_correct C (unpackState x).1 (unpackState x).2.1 (unpackState x).2.2
  simpa only [Prod.eta, packState_unpackState] using h

/-- Every workspace and logical source coordinate is delivered to its named output. -/
theorem swapWord_permutation (x : FullReg C → Bit) (r : FullReg C) :
    Gate.execute (swapWord C) x (terminalPerm C r) = x r := by
  rw [swapWord_full]
  rcases r with w | (s | t) <;> rfl

theorem swapWord_eq_threeShearWord :
    swapWord C = threeShearWord transposeGate
      (workspaceGates C) (injectionGates C) (decoderGates C) := rfl

/-- Generic physical-edge charge, retaining edge identities through any external
annotation. Local V,D words cost zero, giving precisely twelve workspace charges. -/
theorem swapWord_weight (weight : Gate (FullReg C) → ℕ)
    (hTranspose : ∀ g, weight (transposeGate g) = weight g)
    (hV : wordWeight weight (injectionGates C) = 0)
    (hD : wordWeight weight (decoderGates C) = 0) :
    wordWeight weight (swapWord C) = 12 * wordWeight weight (workspaceGates C) := by
  rw [swapWord_eq_threeShearWord]
  exact threeShearWord_weight weight transposeGate hTranspose _ _ _ hV hD

/-- Lift each phase without losing its individual original physical-edge labels. -/
def embedPhase : Phase (Reg C) E → Phase (FullReg C) E
  | .local gs => .local (gs.map (embedGate C))
  | .cross gs => .cross (gs.map fun p => (embedGate C p.1, p.2))

omit [DecidableEq I] in
theorem embedPhase_gates (p : Phase (Reg C) E) :
    (embedPhase C p).gates = p.gates.map (embedGate C) := by
  cases p <;> simp [embedPhase, Phase.gates, List.map_map, Function.comp_def]

omit [DecidableEq I] in
theorem embedPhase_count (p : Phase (Reg C) E) :
    (embedPhase C p).crossCount = p.crossCount := by
  cases p <;> rfl

omit [DecidableEq I] in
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

theorem workspacePhases_valid (hShared : C.SharedCapacity) :
    ∀ p ∈ workspacePhases C, p.Valid (fullHost C) G.endpoint := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact embedPhase_valid C q (phases_valid C hShared T q hq)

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
  reversePhases (workspacePhases C) ++ [.local (injectionGates C)] ++ workspacePhases C ++
  [.local (decoderGates C)] ++ reversePhases (workspacePhases C) ++
  reversePhases [.local (injectionGates C)] ++ workspacePhases C ++
  reversePhases [.local (decoderGates C)]

theorem flatten_forwardPhases : flattenPhases (forwardPhases C) = forwardWord C := by
  simp only [forwardPhases, flattenPhases_append, flatten_reversePhases,
    flatten_workspacePhases, flatten_local_singleton, forwardWord, commutatorWord]

theorem count_forwardPhases : countCrossPhases (forwardPhases C) = 4 * T := by
  simp only [forwardPhases, countCrossPhases_append, count_reversePhases,
    count_workspacePhases, count_local_singleton]
  omega

theorem forwardPhases_valid (hShared : C.SharedCapacity) :
    ∀ p ∈ forwardPhases C, p.Valid (fullHost C) G.endpoint := by
  have hu := workspacePhases_valid C hShared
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
  · exact valid_reversePhases hu p hp
  · exact hv p hp
  · exact hu p hp
  · exact hd p hp
  · exact valid_reversePhases hu p hp
  · exact valid_reversePhases hv p hp
  · exact hu p hp
  · exact valid_reversePhases hd p hp

noncomputable def swapPhases : List (Phase (FullReg C) E) :=
  forwardPhases C ++ transposePhases (forwardPhases C) ++ forwardPhases C

/-- The physically annotated word is exactly the word whose permutation was proved. -/
theorem flatten_swapPhases : flattenPhases (swapPhases C) = swapWord C := by
  simp only [swapPhases, flattenPhases_append, flatten_transposePhases,
    flatten_forwardPhases, swapWord, transposeWord]

/-- Exact cross-layer count, including empty retained layers, for the compiled word. -/
theorem count_swapPhases : countCrossPhases (swapPhases C) = 12 * T := by
  simp only [swapPhases, countCrossPhases_append, count_transposePhases, count_forwardPhases]
  omega

/-- Locality, distinct-register layers, and per-physical-edge layer budget are retained. -/
theorem swapPhases_valid (hShared : C.SharedCapacity) :
    ∀ p ∈ swapPhases C, p.Valid (fullHost C) G.endpoint := by
  intro p hp
  simp only [swapPhases, List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp
  · exact forwardPhases_valid C hShared p hp
  · exact valid_transposePhases (forwardPhases_valid C hShared) p hp
  · exact forwardPhases_valid C hShared p hp

#print axioms execute_forwardWord
#print axioms forwardWord_correct
#print axioms swapWord_correct
#print axioms swapWord_permutation
#print axioms swapWord_weight
#print axioms flatten_swapPhases
#print axioms count_swapPhases
#print axioms swapPhases_valid

end FullLift

end LiLi.LiftCircuit
