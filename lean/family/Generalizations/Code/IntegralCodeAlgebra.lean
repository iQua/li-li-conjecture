import Algebra
import Generalizations.Code.IntegralCausalCode

/-!
# Causal code to a reversible workspace computation

The workspace computation below actually evaluates the locally supported
source/predecessor forms, in chronological rounds. Its clean-subspace transfer
is proved by induction from causality and then supplies `L U J = I`. Actual
inputs to the later commutator remain arbitrary; clean injection is used only
as the definition of the linear map `J`.
-/

namespace LiLi.Generalizations.Code.IntegralCodeAlgebra

open LiLi.InputFamily

variable {V E I : Type*} [Fintype I] [DecidableEq I]
variable {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
variable (C : CausalIntegralCode G source sink T)

abbrev Event := Fin C.eventCount
abbrev Reg := I ⊕ (Event C ⊕ Event C)
abbrev Workspace := Reg C → ℤ

def proxy (i : I) : Reg C := Sum.inl i
def sender (e : Event C) : Reg C := Sum.inr (Sum.inl e)
def receiver (e : Event C) : Reg C := Sum.inr (Sum.inr e)

/-- The original physical host of every permanently allocated register. -/
def host : Reg C → V
  | Sum.inl i => source i
  | Sum.inr (Sum.inl e) => G.endpoint (C.edge e) (C.direction e)
  | Sum.inr (Sum.inr e) => G.endpoint (C.edge e) (!(C.direction e))

theorem source_gate_local (e : Event C) (i : I) (h : C.sourceCoeff e i ≠ 0) :
    host C (proxy C i) = host C (sender C e) := C.source_local e i h

theorem predecessor_gate_local (e p : Event C) (h : C.predecessorCoeff e p ≠ 0) :
    host C (receiver C p) = host C (sender C e) := (C.predecessor_local e p h).1

theorem decoder_proxy_local (i j : I) (h : C.decoderSourceCoeff i j ≠ 0) :
    host C (proxy C j) = sink i := C.decoder_source_local i j h

theorem decoder_receiver_local (i : I) (e : Event C) (h : C.decoderEventCoeff i e ≠ 0) :
    host C (receiver C e) = sink i := C.decoder_event_local i e h

theorem sender_ne_receiver (e p : Event C) : sender C e ≠ receiver C p := by
  simp [sender, receiver]

theorem sender_injective : Function.Injective (sender C) := by
  intro e p h
  simpa [sender] using h

theorem receiver_injective : Function.Injective (receiver C) := by
  intro e p h
  simpa [receiver] using h

/-- Distinct events always use disjoint cross-register pairs, including at shared hosts. -/
theorem cross_pairs_disjoint {e p : Event C} (h : e ≠ p) :
    sender C e ≠ sender C p ∧ sender C e ≠ receiver C p ∧
      receiver C e ≠ sender C p ∧ receiver C e ≠ receiver C p := by
  refine ⟨fun he => h (sender_injective C he), sender_ne_receiver C e p, ?_,
    fun he => h (receiver_injective C he)⟩
  exact (sender_ne_receiver C p e).symm

/-- The shared-capacity budget gives at most one cross event on each edge in a round. -/
theorem cross_edge_unique {e p : Event C}
    (hTime : C.time e = C.time p) (hEdge : C.edge e = C.edge p) : e = p := by
  apply C.shared
  exact Prod.ext hTime hEdge

/-- A sender's actual prescribed linear form in proxy and received registers. -/
noncomputable def localForm (e : Event C) : Workspace C →ₗ[ℤ] ℤ :=
  (∑ i, C.sourceCoeff e i • LinearMap.proj (proxy C i)) +
  ∑ p, C.predecessorCoeff e p • LinearMap.proj (receiver C p)

theorem localForm_apply (e : Event C) (z : Workspace C) :
    localForm C e z = (∑ i, C.sourceCoeff e i • z (proxy C i)) +
      ∑ p, C.predecessorCoeff e p • z (receiver C p) := by
  simp [localForm]

noncomputable def localRoundMap (t : ℕ) : Workspace C →ₗ[ℤ] Workspace C :=
  LinearMap.id + LinearMap.pi (fun r => match r with
    | Sum.inr (Sum.inl e) => if (C.time e).val = t then localForm C e else 0
    | _ => 0)

noncomputable def crossRoundMap (t : ℕ) : Workspace C →ₗ[ℤ] Workspace C :=
  LinearMap.id + LinearMap.pi (fun r => match r with
    | Sum.inr (Sum.inr e) => if (C.time e).val = t then LinearMap.proj (sender C e) else 0
    | _ => 0)

@[simp] theorem localRound_proxy (t : ℕ) (z : Workspace C) (i : I) :
    localRoundMap C t z (proxy C i) = z (proxy C i) := by
  simp [localRoundMap, proxy]

@[simp] theorem localRound_sender (t : ℕ) (z : Workspace C) (e : Event C) :
    localRoundMap C t z (sender C e) =
      z (sender C e) + if (C.time e).val = t then localForm C e z else 0 := by
  simp [localRoundMap, sender]
  split_ifs <;> rfl

@[simp] theorem localRound_receiver (t : ℕ) (z : Workspace C) (e : Event C) :
    localRoundMap C t z (receiver C e) = z (receiver C e) := by
  simp [localRoundMap, receiver]

@[simp] theorem crossRound_proxy (t : ℕ) (z : Workspace C) (i : I) :
    crossRoundMap C t z (proxy C i) = z (proxy C i) := by
  simp [crossRoundMap, proxy]

@[simp] theorem crossRound_sender (t : ℕ) (z : Workspace C) (e : Event C) :
    crossRoundMap C t z (sender C e) = z (sender C e) := by
  simp [crossRoundMap, sender]

@[simp] theorem crossRound_receiver (t : ℕ) (z : Workspace C) (e : Event C) :
    crossRoundMap C t z (receiver C e) =
      z (receiver C e) + if (C.time e).val = t then z (sender C e) else 0 := by
  simp [crossRoundMap, receiver]
  split_ifs <;> rfl

theorem localForm_localRound (e : Event C) (t : ℕ) (z : Workspace C) :
    localForm C e (localRoundMap C t z) = localForm C e z := by
  simp only [localForm_apply, localRound_proxy, localRound_receiver]

noncomputable def localRoundInvMap (t : ℕ) : Workspace C →ₗ[ℤ] Workspace C :=
  LinearMap.id - LinearMap.pi (fun r => match r with
    | Sum.inr (Sum.inl e) => if (C.time e).val = t then localForm C e else 0
    | _ => 0)

noncomputable def crossRoundInvMap (t : ℕ) : Workspace C →ₗ[ℤ] Workspace C :=
  LinearMap.id - LinearMap.pi (fun r => match r with
    | Sum.inr (Sum.inr e) => if (C.time e).val = t then LinearMap.proj (sender C e) else 0
    | _ => 0)

@[simp] theorem localRoundInv_proxy (t : ℕ) (z : Workspace C) (i : I) :
    localRoundInvMap C t z (proxy C i) = z (proxy C i) := by
  simp [localRoundInvMap,proxy]

@[simp] theorem localRoundInv_sender (t : ℕ) (z : Workspace C) (e : Event C) :
    localRoundInvMap C t z (sender C e) =
      z (sender C e) - if (C.time e).val = t then localForm C e z else 0 := by
  simp only [localRoundInvMap,LinearMap.sub_apply,Pi.sub_apply,LinearMap.id_apply,
    LinearMap.pi_apply,sender]
  split_ifs <;> rfl

@[simp] theorem localRoundInv_receiver (t : ℕ) (z : Workspace C) (e : Event C) :
    localRoundInvMap C t z (receiver C e) = z (receiver C e) := by
  simp [localRoundInvMap,receiver]

@[simp] theorem crossRoundInv_proxy (t : ℕ) (z : Workspace C) (i : I) :
    crossRoundInvMap C t z (proxy C i) = z (proxy C i) := by
  simp [crossRoundInvMap,proxy]

@[simp] theorem crossRoundInv_sender (t : ℕ) (z : Workspace C) (e : Event C) :
    crossRoundInvMap C t z (sender C e) = z (sender C e) := by
  simp [crossRoundInvMap,sender]

@[simp] theorem crossRoundInv_receiver (t : ℕ) (z : Workspace C) (e : Event C) :
    crossRoundInvMap C t z (receiver C e) =
      z (receiver C e) - if (C.time e).val = t then z (sender C e) else 0 := by
  simp only [crossRoundInvMap,LinearMap.sub_apply,Pi.sub_apply,LinearMap.id_apply,
    LinearMap.pi_apply,receiver]
  split_ifs <;> rfl

theorem localForm_localRoundInv (e : Event C) (t : ℕ) (z : Workspace C) :
    localForm C e (localRoundInvMap C t z) = localForm C e z := by
  simp only [localForm_apply,localRoundInv_proxy,localRoundInv_receiver]

theorem localRound_leftInverse (t : ℕ) :
    Function.LeftInverse (localRoundInvMap C t) (localRoundMap C t) := by
  intro z
  funext r
  rcases r with i | (e | e)
  · change localRoundInvMap C t (localRoundMap C t z) (proxy C i) = z (proxy C i)
    simp
  · change localRoundInvMap C t (localRoundMap C t z) (sender C e) = z (sender C e)
    simp only [localRoundInv_sender,localRound_sender,localForm_localRound]
    split_ifs <;> simp
  · change localRoundInvMap C t (localRoundMap C t z) (receiver C e) = z (receiver C e)
    simp

theorem localRound_rightInverse (t : ℕ) :
    Function.RightInverse (localRoundInvMap C t) (localRoundMap C t) := by
  intro z
  funext r
  rcases r with i | (e | e)
  · change localRoundMap C t (localRoundInvMap C t z) (proxy C i) = z (proxy C i)
    simp
  · change localRoundMap C t (localRoundInvMap C t z) (sender C e) = z (sender C e)
    simp only [localRound_sender,localRoundInv_sender,localForm_localRoundInv]
    split_ifs <;> simp
  · change localRoundMap C t (localRoundInvMap C t z) (receiver C e) = z (receiver C e)
    simp

theorem crossRound_leftInverse (t : ℕ) :
    Function.LeftInverse (crossRoundInvMap C t) (crossRoundMap C t) := by
  intro z
  funext r
  rcases r with i | (e | e)
  · change crossRoundInvMap C t (crossRoundMap C t z) (proxy C i) = z (proxy C i)
    simp
  · change crossRoundInvMap C t (crossRoundMap C t z) (sender C e) = z (sender C e)
    simp
  · change crossRoundInvMap C t (crossRoundMap C t z) (receiver C e) = z (receiver C e)
    simp only [crossRoundInv_receiver,crossRound_receiver,crossRound_sender]
    split_ifs <;> simp

theorem crossRound_rightInverse (t : ℕ) :
    Function.RightInverse (crossRoundInvMap C t) (crossRoundMap C t) := by
  intro z
  funext r
  rcases r with i | (e | e)
  · change crossRoundMap C t (crossRoundInvMap C t z) (proxy C i) = z (proxy C i)
    simp
  · change crossRoundMap C t (crossRoundInvMap C t z) (sender C e) = z (sender C e)
    simp
  · change crossRoundMap C t (crossRoundInvMap C t z) (receiver C e) = z (receiver C e)
    simp only [crossRound_receiver,crossRoundInv_receiver,crossRoundInv_sender]
    split_ifs <;> simp

noncomputable def localRound (t : ℕ) : Workspace C ≃ₗ[ℤ] Workspace C :=
  LinearEquiv.ofLinearMap (localRoundMap C t) (localRoundInvMap C t)
    (LinearMap.ext (localRound_rightInverse C t))
    (LinearMap.ext (localRound_leftInverse C t))

noncomputable def crossRound (t : ℕ) : Workspace C ≃ₗ[ℤ] Workspace C :=
  LinearEquiv.ofLinearMap (crossRoundMap C t) (crossRoundInvMap C t)
    (LinearMap.ext (crossRound_rightInverse C t))
    (LinearMap.ext (crossRound_leftInverse C t))

/-- Actual chronological local-computation phase followed by the cross layer. -/
noncomputable def round (t : ℕ) : Workspace C ≃ₗ[ℤ] Workspace C :=
  (localRound C t).trans (crossRound C t)

noncomputable def allRounds : ℕ → Workspace C ≃ₗ[ℤ] Workspace C
  | 0 => LinearEquiv.refl ℤ (Workspace C)
  | n + 1 => (allRounds n).trans (round C n)

@[simp] theorem round_apply (t : ℕ) (z : Workspace C) :
    round C t z = crossRoundMap C t (localRoundMap C t z) := rfl

@[simp] theorem allRounds_zero (z : Workspace C) : allRounds C 0 z = z := rfl

@[simp] theorem allRounds_succ (n : ℕ) (z : Workspace C) :
    allRounds C (n + 1) z = round C n (allRounds C n z) := rfl

/-- Clean injection is a matrix definition, never an assumption on actual dirty inputs. -/
noncomputable def J : (I → ℤ) →ₗ[ℤ] Workspace C :=
  LinearMap.pi (fun r => match r with
    | Sum.inl i => LinearMap.proj i
    | _ => 0)

@[simp] theorem J_proxy (x : I → ℤ) (i : I) : J C x (proxy C i) = x i := by
  simp [J, proxy]

@[simp] theorem J_sender (x : I → ℤ) (e : Event C) : J C x (sender C e) = 0 := by
  simp [J, sender]

@[simp] theorem J_receiver (x : I → ℤ) (e : Event C) : J C x (receiver C e) = 0 := by
  simp [J, receiver]

noncomputable def L : Workspace C →ₗ[ℤ] (I → ℤ) :=
  LinearMap.pi (fun i =>
    (∑ j, C.decoderSourceCoeff i j • LinearMap.proj (proxy C j)) +
    ∑ e, C.decoderEventCoeff i e • LinearMap.proj (receiver C e))

theorem L_apply (z : Workspace C) (i : I) :
    L C z i = (∑ j, C.decoderSourceCoeff i j • z (proxy C j)) +
      ∑ e, C.decoderEventCoeff i e • z (receiver C e) := by
  simp [L]

noncomputable def U : Workspace C ≃ₗ[ℤ] Workspace C := allRounds C T

/-- Every stored event value is computed precisely in its prescribed round. -/
def CleanInvariant (n : ℕ) (x : I → ℤ) (z : Workspace C) : Prop :=
  (∀ i, z (proxy C i) = x i) ∧
  (∀ e, z (sender C e) = if (C.time e).val < n then C.value e x else 0) ∧
  (∀ e, z (receiver C e) = if (C.time e).val < n then C.value e x else 0)

theorem cleanInvariant_initial (x : I → ℤ) : CleanInvariant C 0 x (J C x) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> simp

/-- Causality, rather than an assumed transfer identity, justifies local evaluation. -/
theorem localForm_of_cleanInvariant (n : ℕ) (x : I → ℤ) (z : Workspace C)
    (h : CleanInvariant C n x z) (e : Event C) (he : (C.time e).val ≤ n) :
    localForm C e z = C.value e x := by
  rw [localForm_apply, C.value_equation]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [h.1 i]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp : C.predecessorCoeff e p = 0
    · simp [hp]
    · have ht := (C.predecessor_local e p hp).2
      rw [h.2.2 p, ite_eq_left (by omega)]

theorem cleanInvariant_round (n : ℕ) (x : I → ℤ) (z : Workspace C)
    (h : CleanInvariant C n x z) : CleanInvariant C (n + 1) x (round C n z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [round_apply, crossRound_proxy, localRound_proxy] using h.1 i
  · intro e
    simp only [round_apply, crossRound_sender, localRound_sender, h.2.1 e]
    by_cases he : (C.time e).val = n
    · have hf := localForm_of_cleanInvariant C n x z h e (by omega)
      simp [he, hf]
    · have hlt : (C.time e).val < n + 1 ↔ (C.time e).val < n := by omega
      simp [he, hlt]
  · intro e
    simp only [round_apply, crossRound_receiver, localRound_receiver, localRound_sender,
      h.2.1 e, h.2.2 e]
    by_cases he : (C.time e).val = n
    · have hf := localForm_of_cleanInvariant C n x z h e (by omega)
      simp [he, hf]
    · have hlt : (C.time e).val < n + 1 ↔ (C.time e).val < n := by omega
      simp [he, hlt]

theorem cleanInvariant_allRounds (n : ℕ) (x : I → ℤ) :
    CleanInvariant C n x (allRounds C n (J C x)) := by
  induction n with
  | zero => exact cleanInvariant_initial C x
  | succ n ih =>
      rw [allRounds_succ]
      exact cleanInvariant_round C n x _ ih

theorem UJ_proxy (x : I → ℤ) (i : I) : U C (J C x) (proxy C i) = x i :=
  (cleanInvariant_allRounds C T x).1 i

theorem UJ_receiver (x : I → ℤ) (e : Event C) :
    U C (J C x) (receiver C e) = C.value e x := by
  have h := (cleanInvariant_allRounds C T x).2.2 e
  simpa only [U, ite_eq_left (C.time e).isLt] using h

/-- The decoder identity is derived from the causal execution and exact decoder. -/
theorem LUJ (x : I → ℤ) : L C (U C (J C x)) = x := by
  funext i
  simpa only [L_apply, UJ_proxy, UJ_receiver] using C.exact_decoder i x

theorem LUJ_linearMap : (L C).comp ((U C).toLinearMap.comp (J C)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact LUJ C x

/-- This code-derived U,J,L now discharges the formerly explicit algebra hypothesis. -/
theorem code_dirty_workspace_shear (z : Workspace C) (s t : I → ℤ) :
    LiLi.Algebra.commutator (U C) (J C) (L C) (z, s, t) = (z, s, t + s) := by
  exact LiLi.Algebra.dirty_workspace_shear (U C) (J C) (L C) (LUJ C) z s t

#print axioms cleanInvariant_allRounds
#print axioms LUJ
#print axioms code_dirty_workspace_shear

end LiLi.Generalizations.Code.IntegralCodeAlgebra
