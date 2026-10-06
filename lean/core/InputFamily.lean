import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite input-family components

Sources checked: Li--Li, Allerton 2004, §3.2 Propositions 3.1--3.4;
HWZ arXiv:1905.02805v3, §3.1--3.3 and Appendices B,D;
BGS arXiv:1608.06545, Lemma 3.4 and Appendix D.

The Li--Li propositions are the conjectural target, never assumptions.
The colored high-girth existence statement below is an explicit proposition,
not an axiom. No theorem here asserts the full input-family existence without
constructing a graph and a causal code. In particular, numerical recursion
lemmas alone do not constitute such a construction.
-/

namespace LiLi.InputFamily

abbrev Bit := ZMod 2

/-! ## Edge identities and genuinely undirected deleted walks -/

structure EdgeGraph (V E : Type*) where
  endpoint : E → Bool → V
  loopless : ∀ e, endpoint e false ≠ endpoint e true

namespace EdgeGraph

variable {V E : Type*} (G : EdgeGraph V E)

def deleted (F : Set E) : SimpleGraph V where
  Adj u v := ∃ e, e ∉ F ∧
    ((G.endpoint e false = u ∧ G.endpoint e true = v) ∨
     (G.endpoint e true = u ∧ G.endpoint e false = v))
  symm := ⟨by
    rintro u v ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨e, he, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro v ⟨e, _, h | h⟩
    · exact G.loopless e (h.1.trans h.2.symm)
    · exact G.loopless e (h.2.trans h.1.symm)⟩

def OwnPairDistanceAtLeast {I : Type*} (F : Set E)
    (s t : I → V) (b : ℕ) : Prop :=
  ∀ i, ∀ p : (G.deleted F).Walk (s i) (t i), b ≤ p.length

end EdgeGraph

theorem walk_potential_bound {V : Type*} {G : SimpleGraph V}
    (φ : V → ℕ) (hφ : ∀ {u v}, G.Adj u v → φ v ≤ φ u + 1)
    {u v : V} (p : G.Walk u v) : φ v ≤ φ u + p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
      have huv' := hφ huv
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-! ## Exact binary base -/

abbrev OffDiag (q : ℕ) := {p : Fin q × Fin q // p.1 ≠ p.2}
abbrev BaseVertex (q : ℕ) := (Fin q × Bool) ⊕ (Bool ⊕ (OffDiag q × Bool))
abbrev BaseEdge (q : ℕ) := (Fin q × Bool) ⊕ (Unit ⊕ (OffDiag q × Fin 3))

def baseSource {q : ℕ} (i : Fin q) : BaseVertex q := Sum.inl (i, false)
def baseSink {q : ℕ} (i : Fin q) : BaseVertex q := Sum.inl (i, true)
def baseHub {q : ℕ} (b : Bool) : BaseVertex q := Sum.inr (Sum.inl b)
def baseInternal {q : ℕ} (p : OffDiag q) (b : Bool) : BaseVertex q :=
  Sum.inr (Sum.inr (p, b))

def baseEndpoint {q : ℕ} : BaseEdge q → Bool → BaseVertex q
  | Sum.inl (i, false), false => baseSource i
  | Sum.inl (_, false), true => baseHub false
  | Sum.inl (_, true), false => baseHub true
  | Sum.inl (i, true), true => baseSink i
  | Sum.inr (Sum.inl _), false => baseHub false
  | Sum.inr (Sum.inl _), true => baseHub true
  | Sum.inr (Sum.inr (p, j)), false =>
      if j = 0 then baseSource p.val.1
      else if j = 1 then baseInternal p false else baseInternal p true
  | Sum.inr (Sum.inr (p, j)), true =>
      if j = 0 then baseInternal p false
      else if j = 1 then baseInternal p true else baseSink p.val.2

def baseGraph (q : ℕ) : EdgeGraph (BaseVertex q) (BaseEdge q) where
  endpoint := baseEndpoint
  loopless := by
    rintro (⟨i, b⟩ | (_ | ⟨p, j⟩))
    · cases b <;> simp [baseEndpoint, baseSource, baseSink, baseHub]
    · simp [baseEndpoint, baseHub]
    · fin_cases j <;>
        simp [baseEndpoint, baseSource, baseSink, baseInternal]

def baseCut {q : ℕ} : Set (BaseEdge q) := {Sum.inr (Sum.inl ())}

theorem base_terminals_injective (q : ℕ) :
    Function.Injective (fun x : Fin q × Bool => (Sum.inl x : BaseVertex q)) :=
  Sum.inl_injective

theorem base_cut_card (q : ℕ) : (@baseCut q).ncard = 1 := by
  simp [baseCut]

theorem offDiag_card (q : ℕ) : Fintype.card (OffDiag q) = q * (q - 1) := by
  classical
  have hd : Fintype.card {p : Fin q × Fin q // p.1 = p.2} = q := by
    let e : {p : Fin q × Fin q // p.1 = p.2} ≃ Fin q :=
      { toFun := fun p => p.val.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := by rintro ⟨⟨i,j⟩,h⟩; change i = j at h; subst j; rfl
        right_inv := fun _ => rfl }
    simpa using Fintype.card_congr e
  rw [show Fintype.card (OffDiag q) =
    Fintype.card {p : Fin q × Fin q // ¬p.1 = p.2} from rfl]
  rw [Fintype.card_subtype_compl, hd]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]

theorem base_edge_card (q : ℕ) :
    Fintype.card (BaseEdge q) = 2 * q + 1 + 3 * q * (q - 1) := by
  simp only [BaseEdge, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, offDiag_card]
  ring

def basePotential {q : ℕ} (i : Fin q) : BaseVertex q → ℕ
  | Sum.inl (j, false) => if j = i then 0 else 2
  | Sum.inl (j, true) => if j = i then 5 else 3
  | Sum.inr (Sum.inl false) => 1
  | Sum.inr (Sum.inl true) => 4
  | Sum.inr (Sum.inr (p, false)) => if p.val.1 = i then 1 else 3
  | Sum.inr (Sum.inr (p, true)) => if p.val.1 = i then 2 else 4

theorem base_potential_step {q : ℕ} (i : Fin q)
    {u v : BaseVertex q} (h : ((baseGraph q).deleted baseCut).Adj u v) :
    basePotential i v ≤ basePotential i u + 1 := by
  rcases h with ⟨e, he, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
  all_goals
    rcases e with ⟨j, b⟩ | (_ | ⟨p, j⟩)
    · cases b <;> simp [baseGraph, baseEndpoint, baseSource, baseSink,
        baseHub, basePotential] <;> split_ifs <;> omega
    · exact False.elim (he (by simp [baseCut]))
    · have hne := p.property
      by_cases hp1 : p.val.1 = i <;> by_cases hp2 : p.val.2 = i <;>
        fin_cases j <;> simp_all [baseGraph, baseEndpoint, baseSource,
          baseSink, baseInternal, basePotential]

theorem base_deleted_distance_lower (q : ℕ) :
    (baseGraph q).OwnPairDistanceAtLeast baseCut baseSource baseSink 5 := by
  intro i p
  have h := walk_potential_bound (basePotential i) (base_potential_step i) p
  simpa [baseSource, baseSink, basePotential] using h

def xorDecode {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bit) (i : I) : Bit :=
  (∑ j, x j) - ∑ j ∈ Finset.univ.erase i, x j

theorem xorDecode_correct {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bit) (i : I) : xorDecode x i = x i := by
  classical
  have h := Finset.sum_erase_add (s := Finset.univ) (f := x) (by simp : i ∈ Finset.univ)
  unfold xorDecode
  rw [← h]
  ring

theorem bit_sub_eq_add (x y : Bit) : x - y = x + y := by
  have hy : -y = y := ZMod.neg_eq_self_mod_two y
  simp [sub_eq_add_neg, hy]

theorem exact_transfer_substitution {I X : Type*} (transfer : (I → Bit) → I → Bit)
    (exact : ∀ x, transfer x = x) (payload : X → I → Bit) :
    ∀ x, transfer (payload x) = payload x := fun x => exact (payload x)

/-! ## Causal scalar-linear code contract

All payloads are functions of the true ultimate input tuple. The equations and
strict time inequalities witness local implementability. Opposite directions
share one physical edge identity; `SharedCapacity` is stronger than the
full-duplex budget in the structure.
-/

structure CausalBinaryCode {V E I : Type*} [Fintype I]
    (G : EdgeGraph V E) (source sink : I → V) (T : ℕ) where
  eventCount : ℕ
  time : Fin eventCount → Fin T
  edge : Fin eventCount → E
  direction : Fin eventCount → Bool
  sourceCoeff : Fin eventCount → I → Bit
  predecessorCoeff : Fin eventCount → Fin eventCount → Bit
  payload : Fin eventCount → ((I → Bit) →ₗ[Bit] Bit)
  source_local : ∀ e i, sourceCoeff e i ≠ 0 →
    source i = G.endpoint (edge e) (direction e)
  predecessor_local : ∀ e p, predecessorCoeff e p ≠ 0 →
    G.endpoint (edge p) (!(direction p)) = G.endpoint (edge e) (direction e) ∧
    (time p).val < (time e).val
  payload_equation : ∀ e x, payload e x =
    (∑ i, sourceCoeff e i * x i) +
    ∑ p, predecessorCoeff e p * payload p x
  decoderSourceCoeff : I → I → Bit
  decoderEventCoeff : I → Fin eventCount → Bit
  decoder_source_local : ∀ i j, decoderSourceCoeff i j ≠ 0 → source j = sink i
  decoder_event_local : ∀ i e, decoderEventCoeff i e ≠ 0 →
    G.endpoint (edge e) (!(direction e)) = sink i
  exact_decoder : ∀ i x,
    (∑ j, decoderSourceCoeff i j * x j) +
    (∑ e, decoderEventCoeff i e * payload e x) = x i
  fullDuplexBudget : Function.Injective
    (fun e => (time e, edge e, direction e))

namespace CausalBinaryCode

variable {V E I : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

def SharedCapacity : Prop := Function.Injective (fun e => (C.time e, C.edge e))

def serializedTime (e : Fin C.eventCount) : Fin (2 * T) :=
  ⟨2 * (C.time e).val + if C.direction e then 1 else 0, by
    have ht := (C.time e).isLt
    split <;> omega⟩

theorem serialization_strict {e p : Fin C.eventCount}
    (h : (C.time p).val < (C.time e).val) :
    (C.serializedTime p).val < (C.serializedTime e).val := by
  simp only [serializedTime]
  split_ifs <;> omega

theorem serialization_shared :
    Function.Injective (fun e => (C.serializedTime e, C.edge e)) := by
  intro e p h
  have ht : (C.serializedTime e).val = (C.serializedTime p).val :=
    congrArg (fun x => x.1.val) h
  have he : C.edge e = C.edge p := congrArg Prod.snd h
  apply C.fullDuplexBudget
  simp only [serializedTime] at ht
  have heq : C.time e = C.time p := by
    apply Fin.ext
    split_ifs at ht <;> omega
  have hd : C.direction e = C.direction p := by
    cases hde : C.direction e <;> cases hdp : C.direction p <;>
      simp_all <;> omega
  simp [heq, he, hd]

def serialize : CausalBinaryCode G source sink (2 * T) where
  eventCount := C.eventCount
  time := C.serializedTime
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payload := C.payload
  source_local := C.source_local
  predecessor_local := by
    intro e p hp
    exact ⟨(C.predecessor_local e p hp).1,
      C.serialization_strict (C.predecessor_local e p hp).2⟩
  payload_equation := C.payload_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local := C.decoder_source_local
  decoder_event_local := C.decoder_event_local
  exact_decoder := C.exact_decoder
  fullDuplexBudget := by
    intro e p h
    apply C.serialization_shared
    exact congrArg (fun x => (x.1, x.2.1)) h

theorem serialize_shared : C.serialize.SharedCapacity := C.serialization_shared

end CausalBinaryCode



/-! ## Reifying local linear knowledge into a causal code

This interface is useful for composition: finite-dimensional local span
membership is converted to the explicit source/predecessor coefficients used
by the circuit compiler. It does not assume a composed code as input.
-/

abbrev LinearForm (I : Type*) := (I → Bit) →ₗ[Bit] Bit

noncomputable def availableForm {V I Ev : Type*}
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → LinearForm I) (v : V) (t : ℕ) : I ⊕ Ev → LinearForm I := by
  classical
  exact fun z => match z with
    | Sum.inl i => (if source i = v then (1 : Bit) else 0) • LinearMap.proj i
    | Sum.inr e => (if time e < t ∧ receiver e = v then (1 : Bit) else 0) • payload e

def localKnowledge {V I Ev : Type*}
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → LinearForm I) (v : V) (t : ℕ) : Submodule Bit (LinearForm I) :=
  Submodule.span Bit (Set.range (availableForm source receiver time payload v t))

theorem localKnowledge_coefficients {V I Ev : Type*} [Fintype I] [Fintype Ev]
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → LinearForm I) (v : V) (t : ℕ) (f : LinearForm I)
    (hf : f ∈ localKnowledge source receiver time payload v t) :
    ∃ s : I → Bit, ∃ p : Ev → Bit,
      (∀ i, s i ≠ 0 → source i = v) ∧
      (∀ e, p e ≠ 0 → time e < t ∧ receiver e = v) ∧
      ∀ x, f x = (∑ i, s i * x i) + ∑ e, p e * payload e x := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Bit).mp hf
  let s : I → Bit := fun i => c (Sum.inl i) * (if source i = v then 1 else 0)
  let p : Ev → Bit := fun e => c (Sum.inr e) *
    (if time e < t ∧ receiver e = v then 1 else 0)
  refine ⟨s, p, ?_, ?_, ?_⟩
  · intro i hi
    by_contra h
    exact hi (by simp [s, h])
  · intro e he
    by_contra h
    exact he (by simp [p, h])
  · intro x
    have hx := congrArg (fun L : LinearForm I => L x) hc
    simpa [availableForm, Fintype.sum_sum_type, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, s, p, mul_assoc, apply_ite, ite_apply] using hx.symm

noncomputable def CausalBinaryCode.ofLocalKnowledge {V E I : Type*} [Fintype I]
    (G : EdgeGraph V E) (source sink : I → V) (T n : ℕ)
    (time : Fin n → Fin T) (edge : Fin n → E) (direction : Fin n → Bool)
    (payload : Fin n → LinearForm I)
    (budget : Function.Injective (fun e => (time e, edge e, direction e)))
    (sendKnown : ∀ e, payload e ∈
      localKnowledge source (fun p => G.endpoint (edge p) (!(direction p)))
        (fun p => (time p).val) payload (G.endpoint (edge e) (direction e)) (time e).val)
    (decodeKnown : ∀ i, LinearMap.proj i ∈
      localKnowledge source (fun p => G.endpoint (edge p) (!(direction p)))
        (fun p => (time p).val) payload (sink i) T) :
    CausalBinaryCode G source sink T := by
  classical
  let hs e := localKnowledge_coefficients source
    (fun p => G.endpoint (edge p) (!(direction p))) (fun p => (time p).val) payload
    (G.endpoint (edge e) (direction e)) (time e).val (payload e) (sendKnown e)
  let hd i := localKnowledge_coefficients source
    (fun p => G.endpoint (edge p) (!(direction p))) (fun p => (time p).val) payload
    (sink i) T (LinearMap.proj i) (decodeKnown i)
  choose sc pc hsc hpc heq using hs
  choose dsc dpc hdsc hdpc hdeq using hd
  exact {
    eventCount := n, time := time, edge := edge, direction := direction
    sourceCoeff := sc, predecessorCoeff := pc, payload := payload
    source_local := hsc
    predecessor_local := fun e p hp => ⟨(hpc e p hp).2, (hpc e p hp).1⟩
    payload_equation := heq
    decoderSourceCoeff := dsc, decoderEventCoeff := dpc
    decoder_source_local := hdsc
    decoder_event_local := fun i e he => (hdpc i e he).2
    exact_decoder := fun i x => (hdeq i x).symm
    fullDuplexBudget := budget }


theorem localKnowledge_source {V I Ev : Type*}
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → LinearForm I) (i : I) (t : ℕ) :
    LinearMap.proj i ∈ localKnowledge source receiver time payload (source i) t := by
  classical
  apply Submodule.subset_span
  refine ⟨Sum.inl i, ?_⟩
  simp [availableForm]

theorem localKnowledge_received {V I Ev : Type*}
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → LinearForm I) (e : Ev) {t : ℕ} (ht : time e < t) :
    payload e ∈ localKnowledge source receiver time payload (receiver e) t := by
  classical
  apply Submodule.subset_span
  refine ⟨Sum.inr e, ?_⟩
  simp [availableForm, ht]

theorem localKnowledge_mono {V I Ev : Type*}
    (source : I → V) (receiver : Ev → V) (time : Ev → ℕ)
    (payload : Ev → LinearForm I) (v : V) {t t' : ℕ} (ht : t ≤ t') :
    localKnowledge source receiver time payload v t ≤
      localKnowledge source receiver time payload v t' := by
  classical
  apply Submodule.span_le.mpr
  rintro f ⟨i | e, rfl⟩
  · by_cases h : source i = v
    · simpa [availableForm, h] using
        (localKnowledge_source source receiver time payload i t')
    · simp [availableForm, h]
  · by_cases h : time e < t ∧ receiver e = v
    · simpa [availableForm, h] using
        (localKnowledge_received source receiver time payload e (h.1.trans_le ht))
    · simp [availableForm, h]

namespace CausalBinaryCode

variable {V E I J : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

theorem substituted_payload_mem (P : (J → Bit) →ₗ[Bit] (I → Bit))
    (K : Submodule Bit (LinearForm J)) (e : Fin C.eventCount)
    (hs : ∀ i, C.sourceCoeff e i ≠ 0 → (LinearMap.proj i).comp P ∈ K)
    (hp : ∀ p, C.predecessorCoeff e p ≠ 0 → (C.payload p).comp P ∈ K) :
    (C.payload e).comp P ∈ K := by
  have heq : (C.payload e).comp P =
      (∑ i, C.sourceCoeff e i • ((LinearMap.proj i).comp P)) +
      ∑ p, C.predecessorCoeff e p • ((C.payload p).comp P) := by
    ext x
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      using C.payload_equation e (P x)
  rw [heq]
  apply K.add_mem
  · apply K.sum_mem
    intro i _
    by_cases h : C.sourceCoeff e i = 0
    · simp [h]
    · exact K.smul_mem _ (hs i h)
  · apply K.sum_mem
    intro p _
    by_cases h : C.predecessorCoeff e p = 0
    · simp [h]
    · exact K.smul_mem _ (hp p h)

theorem substituted_decoder_mem (P : (J → Bit) →ₗ[Bit] (I → Bit))
    (K : Submodule Bit (LinearForm J)) (i : I)
    (hs : ∀ j, C.decoderSourceCoeff i j ≠ 0 → (LinearMap.proj j).comp P ∈ K)
    (hp : ∀ e, C.decoderEventCoeff i e ≠ 0 → (C.payload e).comp P ∈ K) :
    (LinearMap.proj i).comp P ∈ K := by
  have heq : (LinearMap.proj i).comp P =
      (∑ j, C.decoderSourceCoeff i j • ((LinearMap.proj j).comp P)) +
      ∑ e, C.decoderEventCoeff i e • ((C.payload e).comp P) := by
    ext x
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      using (C.exact_decoder i (P x)).symm
  rw [heq]
  apply K.add_mem
  · apply K.sum_mem
    intro j _
    by_cases h : C.decoderSourceCoeff i j = 0
    · simp [h]
    · exact K.smul_mem _ (hs j h)
  · apply K.sum_mem
    intro e _
    by_cases h : C.decoderEventCoeff i e = 0
    · simp [h]
    · exact K.smul_mem _ (hp e h)

/-- A genuine causal composition lemma: the inner input tuple can consist of
arbitrary, correlated linear forms already known before the subroutine. Each
inner event is placed at its actual offset and receiver in a global schedule.
The result proves every send locally computable and every output available.
No independence of intermediate payloads appears in the hypotheses. -/
theorem placed_subroutine_correct {W Ev : Type*}
    (globalSource : J → W) (globalReceiver : Ev → W)
    (globalTime : Ev → ℕ) (globalPayload : Ev → LinearForm J)
    (host : V → W) (offset : ℕ) (place : Fin C.eventCount → Ev)
    (P : (J → Bit) →ₗ[Bit] (I → Bit))
    (time_eq : ∀ e, globalTime (place e) = offset + (C.time e).val)
    (receiver_eq : ∀ e, globalReceiver (place e) =
      host (G.endpoint (C.edge e) (!(C.direction e))))
    (payload_eq : ∀ e, globalPayload (place e) = (C.payload e).comp P)
    (inputKnown : ∀ i, (LinearMap.proj i).comp P ∈
      localKnowledge globalSource globalReceiver globalTime globalPayload (host (source i)) offset) :
    (∀ e, (C.payload e).comp P ∈
      localKnowledge globalSource globalReceiver globalTime globalPayload
        (host (G.endpoint (C.edge e) (C.direction e))) (offset + (C.time e).val)) ∧
    (∀ i, (LinearMap.proj i).comp P ∈
      localKnowledge globalSource globalReceiver globalTime globalPayload (host (sink i)) (offset + T)) := by
  constructor
  · intro e
    apply C.substituted_payload_mem P
    · intro i hi
      have hh := inputKnown i
      rw [C.source_local e i hi] at hh
      exact localKnowledge_mono _ _ _ _ _ (by omega) hh
    · intro p hp
      obtain ⟨hloc, ht⟩ := C.predecessor_local e p hp
      have hh := localKnowledge_received globalSource globalReceiver globalTime globalPayload
        (place p) (t := offset + (C.time e).val) (by rw [time_eq]; omega)
      simpa [payload_eq, receiver_eq, hloc] using hh
  · intro i
    apply C.substituted_decoder_mem P
    · intro j hj
      have hh := inputKnown j
      rw [C.decoder_source_local i j hj] at hh
      exact localKnowledge_mono _ _ _ _ _ (by omega) hh
    · intro e he
      have ht := (C.time e).isLt
      have hh := localKnowledge_received globalSource globalReceiver globalTime globalPayload
        (place e) (t := offset + T) (by rw [time_eq]; omega)
      simpa [payload_eq, receiver_eq, C.decoder_event_local i e he] using hh

end CausalBinaryCode

/-! ## An actual exact three-round code on the finite base graph -/

private def selectCoeff {E : Type*} [DecidableEq E] (a e : E) : Bit :=
  if e = a then 1 else 0

private theorem sum_select {E J : Type*} [Fintype E] [Fintype J] [DecidableEq E]
    (f : J → E) (v : E → Bit) :
    (∑ e, (∑ j, selectCoeff (f j) e) * v e) = ∑ j, v (f j) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [selectCoeff]

private theorem select_sum_support {E J : Type*} [Fintype J] [DecidableEq E]
    (f : J → E) (e : E) (h : (∑ j, selectCoeff (f j) e) ≠ 0) :
    ∃ j, e = f j := by
  by_contra h'
  apply h
  apply Finset.sum_eq_zero
  intro j _
  have hj : e ≠ f j := by intro he; exact h' ⟨j, he⟩
  simp [selectCoeff, hj]

private def centralEdge {q : ℕ} : BaseEdge q := Sum.inr (Sum.inl ())
private def sourceEdge {q : ℕ} (i : Fin q) : BaseEdge q := Sum.inl (i, false)
private def sinkEdge {q : ℕ} (i : Fin q) : BaseEdge q := Sum.inl (i, true)
private def sideEdge {q : ℕ} (p : OffDiag q) (j : Fin 3) : BaseEdge q :=
  Sum.inr (Sum.inr (p, j))

private def baseTime {q : ℕ} : BaseEdge q → Fin 3
  | Sum.inl (_, false) => 0
  | Sum.inl (_, true) => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (_, j)) => j

private def basePayload {q : ℕ} : BaseEdge q → ((Fin q → Bit) →ₗ[Bit] Bit)
  | Sum.inl (i, false) => LinearMap.proj i
  | Sum.inl (_, true) => ∑ i, LinearMap.proj i
  | Sum.inr (Sum.inl _) => ∑ i, LinearMap.proj i
  | Sum.inr (Sum.inr (p, _)) => LinearMap.proj p.val.1

private def baseSourceCoeff {q : ℕ} : BaseEdge q → Fin q → Bit
  | Sum.inl (i, false), j => selectCoeff i j
  | Sum.inr (Sum.inr (p, z)), j => if z = 0 then selectCoeff p.val.1 j else 0
  | _, _ => 0

private def basePredecessorCoeff {q : ℕ} : BaseEdge q → BaseEdge q → Bit
  | Sum.inl (_, false), _ => 0
  | Sum.inl (_, true), e => selectCoeff centralEdge e
  | Sum.inr (Sum.inl _), e => ∑ i, selectCoeff (sourceEdge i) e
  | Sum.inr (Sum.inr (p, z)), e =>
      if z = 1 then selectCoeff (sideEdge p 0) e
      else if z = 2 then selectCoeff (sideEdge p 1) e else 0

private theorem base_source_local {q : ℕ} (e : BaseEdge q) (i : Fin q)
    (h : baseSourceCoeff e i ≠ 0) : baseSource i = baseEndpoint e false := by
  rcases e with ⟨j,b⟩ | (_ | ⟨p,z⟩)
  · cases b
    · simp [baseSourceCoeff, selectCoeff] at h
      subst i
      rfl
    · simp [baseSourceCoeff] at h
  · simp [baseSourceCoeff] at h
  · fin_cases z
    · simp [baseSourceCoeff, selectCoeff] at h
      subst i
      simp [baseEndpoint]
    · simp [baseSourceCoeff] at h
    · simp [baseSourceCoeff] at h

private theorem base_predecessor_local {q : ℕ} (e p : BaseEdge q)
    (h : basePredecessorCoeff e p ≠ 0) :
    baseEndpoint p true = baseEndpoint e false ∧
    (baseTime p).val < (baseTime e).val := by
  rcases e with ⟨j,b⟩ | (_ | ⟨s,z⟩)
  · cases b
    · simp [basePredecessorCoeff] at h
    · simp [basePredecessorCoeff, selectCoeff] at h
      subst p
      simp [centralEdge, baseEndpoint, baseTime]
  · obtain ⟨i, rfl⟩ := select_sum_support sourceEdge p h
    simp [sourceEdge, baseEndpoint, baseTime]
  · fin_cases z
    · simp [basePredecessorCoeff] at h
    · simp [basePredecessorCoeff, selectCoeff] at h
      subst p
      simp [sideEdge, baseEndpoint, baseTime]
    · simp [basePredecessorCoeff, selectCoeff] at h
      subst p
      simp [sideEdge, baseEndpoint, baseTime]

private theorem base_payload_equation {q : ℕ} (e : BaseEdge q) (x : Fin q → Bit) :
    basePayload e x = (∑ i, baseSourceCoeff e i * x i) +
      ∑ p, basePredecessorCoeff e p * basePayload p x := by
  rcases e with ⟨j,b⟩ | (_ | ⟨s,z⟩)
  · cases b <;> simp [basePayload, baseSourceCoeff, basePredecessorCoeff,
      selectCoeff, centralEdge, LinearMap.sum_apply]
  · change (∑ i, LinearMap.proj i) x =
      (∑ i, (0 : Bit) * x i) + ∑ p, (∑ i, selectCoeff (sourceEdge i) p) * basePayload p x
    rw [sum_select]
    simp [basePayload, sourceEdge, LinearMap.sum_apply]
  · fin_cases z <;> simp [basePayload, baseSourceCoeff, basePredecessorCoeff,
      selectCoeff, sideEdge]

private def baseDecodeEvent {q : ℕ} (i : Fin q) : Option {j : Fin q // j ≠ i} → BaseEdge q
  | none => sinkEdge i
  | some j => sideEdge ⟨(j.val, i), j.property⟩ 2

private def baseDecoderCoeff {q : ℕ} (i : Fin q) (e : BaseEdge q) : Bit :=
  ∑ j, selectCoeff (baseDecodeEvent i j) e

private theorem base_decoder_local {q : ℕ} (i : Fin q) (e : BaseEdge q)
    (h : baseDecoderCoeff i e ≠ 0) : baseEndpoint e true = baseSink i := by
  obtain ⟨j, rfl⟩ := select_sum_support (baseDecodeEvent i) e h
  cases j <;> simp [baseDecodeEvent, sinkEdge, sideEdge, baseEndpoint]

private theorem base_decoder_exact {q : ℕ} (i : Fin q) (x : Fin q → Bit) :
    (∑ e, baseDecoderCoeff i e * basePayload e x) = x i := by
  unfold baseDecoderCoeff
  rw [sum_select]
  simp only [Fintype.sum_option, baseDecodeEvent, sinkEdge, sideEdge,
    basePayload, LinearMap.sum_apply, LinearMap.proj_apply]
  have h : (∑ j : {j : Fin q // j ≠ i}, x j.val) + x i = ∑ j, x j := by
    simpa [add_comm] using (Fintype.sum_eq_add_sum_subtype_ne x i).symm
  have hb (z : Bit) : z + z = 0 := by
    have hn := ZMod.neg_eq_self_mod_two z
    calc z + z = z + -z := by rw [hn]
         _ = 0 := add_neg_cancel z
  rw [← h]
  calc
    _ = (∑ j : {j : Fin q // j ≠ i}, x j.val) +
        (∑ j : {j : Fin q // j ≠ i}, x j.val) + x i := by ring
    _ = x i := by rw [hb, zero_add]

noncomputable def baseCode (q : ℕ) :
    CausalBinaryCode (baseGraph q) baseSource baseSink 3 := by
  let ε : Fin (Fintype.card (BaseEdge q)) ≃ BaseEdge q := (Fintype.equivFin _).symm
  refine {
    eventCount := Fintype.card (BaseEdge q)
    time := fun e => baseTime (ε e)
    edge := ε
    direction := fun _ => false
    sourceCoeff := fun e => baseSourceCoeff (ε e)
    predecessorCoeff := fun e p => basePredecessorCoeff (ε e) (ε p)
    payload := fun e => basePayload (ε e)
    source_local := ?_
    predecessor_local := ?_
    payload_equation := ?_
    decoderSourceCoeff := fun _ _ => 0
    decoderEventCoeff := fun i e => baseDecoderCoeff i (ε e)
    decoder_source_local := ?_
    decoder_event_local := ?_
    exact_decoder := ?_
    fullDuplexBudget := ?_ }
  · exact fun e i h => base_source_local (ε e) i h
  · exact fun e p h => base_predecessor_local (ε e) (ε p) h
  · intro e x
    rw [ε.sum_comp (fun p => basePredecessorCoeff (ε e) p * basePayload p x)]
    exact base_payload_equation (ε e) x
  · simp
  · exact fun i e h => base_decoder_local i (ε e) h
  · intro i x
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    rw [ε.sum_comp (fun e => baseDecoderCoeff i e * basePayload e x)]
    exact base_decoder_exact i x
  · intro e p h
    exact ε.injective (congrArg (fun x => x.2.1) h)

theorem baseCode_shared (q : ℕ) : (baseCode q).SharedCapacity := by
  intro e p h
  exact (Fintype.equivFin (BaseEdge q)).symm.injective (congrArg Prod.snd h)


theorem base_deleted_distance_attained {q : ℕ} (i j : Fin q) (hji : j ≠ i) :
    ∃ p : ((baseGraph q).deleted baseCut).Walk (baseSource i) (baseSink i),
      p.length = 5 := by
  let pji : OffDiag q := ⟨(j, i), hji⟩
  have h₁ : ((baseGraph q).deleted baseCut).Adj (baseSource i) (baseHub false) :=
    ⟨sourceEdge i, by simp [sourceEdge, baseCut], Or.inl ⟨rfl, rfl⟩⟩
  have h₂ : ((baseGraph q).deleted baseCut).Adj (baseHub false) (baseSource j) :=
    ⟨sourceEdge j, by simp [sourceEdge, baseCut], Or.inr ⟨rfl, rfl⟩⟩
  have h₃ : ((baseGraph q).deleted baseCut).Adj (baseSource j) (baseInternal pji false) :=
    ⟨sideEdge pji 0, by simp [sideEdge, baseCut], Or.inl ⟨rfl, rfl⟩⟩
  have h₄ : ((baseGraph q).deleted baseCut).Adj
      (baseInternal pji false) (baseInternal pji true) :=
    ⟨sideEdge pji 1, by simp [sideEdge, baseCut], Or.inl ⟨rfl, rfl⟩⟩
  have h₅ : ((baseGraph q).deleted baseCut).Adj (baseInternal pji true) (baseSink i) :=
    ⟨sideEdge pji 2, by simp [sideEdge, baseCut], Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.nil))))), rfl⟩

theorem base_connected (q : ℕ) : ((baseGraph q).deleted ∅).Connected := by
  have hedge (e : BaseEdge q) : ((baseGraph q).deleted ∅).Reachable
      (baseEndpoint e false) (baseEndpoint e true) :=
    SimpleGraph.Adj.reachable ⟨e, Set.notMem_empty e, Or.inl ⟨rfl, rfl⟩⟩
  have hcent : ((baseGraph q).deleted ∅).Reachable (baseHub false) (baseHub true) :=
    hedge centralEdge
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨baseHub false, ?_⟩
  rintro (⟨i,b⟩ | (b | ⟨p,b⟩))
  · cases b
    · exact (hedge (sourceEdge i)).symm
    · exact hcent.trans (hedge (sinkEdge i))
  · cases b
    · exact SimpleGraph.Reachable.refl _
    · exact hcent
  · cases b
    · exact ((hedge (sourceEdge p.val.1)).symm).trans (hedge (sideEdge p 0))
    · exact (((hedge (sourceEdge p.val.1)).symm).trans
        (hedge (sideEdge p 0))).trans (hedge (sideEdge p 1))

/-! ## A concrete finite complementary-color cover interface -/

/-- The equivalence is the edge set, identified from either side. Its two
color preservation laws say this is a finite cover of K_{k,d}. -/
structure ColoredCover (d k : ℕ) where
  nLeft : ℕ
  nRight : ℕ
  left_nonempty : 0 < nLeft
  right_nonempty : 0 < nRight
  edgeEquiv : (Fin nLeft × Fin d) ≃ (Fin nRight × Fin k)
  leftType : Fin nLeft → Fin k
  rightType : Fin nRight → Fin d
  first_color : ∀ l c, rightType (edgeEquiv (l, c)).1 = c
  second_color : ∀ l c, (edgeEquiv (l, c)).2 = leftType l

namespace ColoredCover

variable {d k : ℕ} (C : ColoredCover d k)

def graph : SimpleGraph (Fin C.nLeft ⊕ Fin C.nRight) where
  Adj u v := match u, v with
    | Sum.inl l, Sum.inr r => ∃ c, (C.edgeEquiv (l, c)).1 = r
    | Sum.inr r, Sum.inl l => ∃ c, (C.edgeEquiv (l, c)).1 = r
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) <;> simp_all⟩
  loopless := ⟨by rintro (u | u) <;> simp_all⟩

theorem degree_identity : C.nLeft * d = C.nRight * k := by
  have h := Fintype.card_congr C.edgeEquiv
  simpa using h

theorem different_arcs_different_right (l : Fin C.nLeft) :
    Function.Injective (fun c => (C.edgeEquiv (l, c)).1) := by
  intro c c' h
  have h' := congrArg C.rightType h
  simpa only [C.first_color] using h'

theorem different_sessions_different_left (r : Fin C.nRight) :
    Function.Injective (fun j => (C.edgeEquiv.symm (r, j)).1) := by
  intro j j' h
  have hc (j : Fin k) : C.leftType (C.edgeEquiv.symm (r, j)).1 = j := by
    have hx := C.second_color (C.edgeEquiv.symm (r, j)).1
      (C.edgeEquiv.symm (r, j)).2
    simpa using hx.symm
  have h' := congrArg C.leftType h
  simpa only [hc] using h'

def GirthAtLeast (g : ℕ) : Prop :=
  ∀ v, ∀ p : C.graph.Walk v v, p.IsCycle → g ≤ p.length

end ColoredCover

/-! ## Canonical product vertex identifications

Disjoint inner terminals are represented by `(Fin k × Bool) ⊕ W`.
The quotient has a canonical presentation: outer vertices survive, and each
inner nonterminal survives separately. This proves that no same-copy inner
vertices collapse, directly from the cover's incidence bijection and loopless
outer arc endpoints. It is not a postulated injective quotient map.
-/

def innerEmbedding {d k : ℕ} (C : ColoredCover d k) {V W : Type*}
    (arc : Fin d → Bool → V) (r : Fin C.nRight) :
    ((Fin k × Bool) ⊕ W) → ((Fin C.nLeft × V) ⊕ (Fin C.nRight × W))
  | Sum.inl (j, b) => Sum.inl ((C.edgeEquiv.symm (r, j)).1, arc (C.rightType r) b)
  | Sum.inr w => Sum.inr (r, w)

theorem bool_endpoint_injective {V : Type*} (f : Bool → V)
    (hf : f false ≠ f true) : Function.Injective f := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem innerEmbedding_injective {d k : ℕ} (C : ColoredCover d k)
    {V W : Type*} (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true) (r : Fin C.nRight) :
    Function.Injective (innerEmbedding (W := W) C arc r) := by
  rintro (⟨j, b⟩ | w) (⟨j', b'⟩ | w') h
  · simp only [innerEmbedding, Sum.inl.injEq, Prod.mk.injEq] at h
    have hj := C.different_sessions_different_left r h.1
    have hb := bool_endpoint_injective (arc (C.rightType r)) (harc _) h.2
    simp [hj, hb]
  · simp [innerEmbedding] at h
  · simp [innerEmbedding] at h
  · simpa [innerEmbedding] using h

theorem mapped_inner_edge_loopless {d k : ℕ} (C : ColoredCover d k)
    {V W E : Type*} (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true)
    (G : EdgeGraph ((Fin k × Bool) ⊕ W) E) (r : Fin C.nRight) (e : E) :
    innerEmbedding C arc r (G.endpoint e false) ≠
      innerEmbedding C arc r (G.endpoint e true) := by
  intro h
  exact G.loopless e (innerEmbedding_injective C arc harc r h)

theorem product_outer_terminals_injective {L V I W : Type*}
    (terminal : I → V) (ht : Function.Injective terminal) :
    Function.Injective
      (fun p : L × I => (Sum.inl (p.1, terminal p.2) : (L × V) ⊕ W)) := by
  rintro ⟨l, i⟩ ⟨l', i'⟩ h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h
  simp [h.1, ht h.2]



/-! The canonical presentation really is the quotient generated by the
original zero-length interface connectors, rather than an unrelated graph. -/

abbrev ExpandedProductVertex {d k : ℕ} (C : ColoredCover d k) (V W : Type*) :=
  (Fin C.nLeft × V) ⊕ (Fin C.nRight × ((Fin k × Bool) ⊕ W))

def collapseVertex {d k : ℕ} (C : ColoredCover d k) {V W : Type*}
    (arc : Fin d → Bool → V) :
    ExpandedProductVertex C V W → ((Fin C.nLeft × V) ⊕ (Fin C.nRight × W))
  | Sum.inl lv => Sum.inl lv
  | Sum.inr (r, v) => innerEmbedding C arc r v

def connector {d k : ℕ} (C : ColoredCover d k) {V W : Type*}
    (arc : Fin d → Bool → V) (u v : ExpandedProductVertex C V W) : Prop :=
  ∃ r j b, u = Sum.inl ((C.edgeEquiv.symm (r, j)).1, arc (C.rightType r) b) ∧
    v = Sum.inr (r, Sum.inl (j, b))

theorem connector_of_incidence {d k : ℕ} (C : ColoredCover d k) {V W : Type*}
    (arc : Fin d → Bool → V) (l : Fin C.nLeft) (c : Fin d) (b : Bool) :
    connector (W := W) C arc (Sum.inl (l, arc c b))
      (Sum.inr ((C.edgeEquiv (l, c)).1, Sum.inl ((C.edgeEquiv (l, c)).2, b))) := by
  refine ⟨(C.edgeEquiv (l, c)).1, (C.edgeEquiv (l, c)).2, b, ?_, rfl⟩
  simp [C.first_color]

private def expandedRepresentative {d k : ℕ} (C : ColoredCover d k) {V W : Type*} :
    ((Fin C.nLeft × V) ⊕ (Fin C.nRight × W)) → ExpandedProductVertex C V W
  | Sum.inl lv => Sum.inl lv
  | Sum.inr (r, w) => Sum.inr (r, Sum.inr w)

private theorem connector_normalize {d k : ℕ} (C : ColoredCover d k) {V W : Type*}
    (arc : Fin d → Bool → V) (u : ExpandedProductVertex C V W) :
    Relation.EqvGen (connector C arc) u
      (expandedRepresentative C (collapseVertex C arc u)) := by
  rcases u with lv | ⟨r, ⟨j,b⟩ | w⟩
  · exact .refl _
  · exact .symm _ _ (.rel _ _ ⟨r, j, b, rfl, rfl⟩)
  · exact .refl _

theorem collapse_eq_iff_connector_equivalent {d k : ℕ} (C : ColoredCover d k)
    {V W : Type*} (arc : Fin d → Bool → V) (u v : ExpandedProductVertex C V W) :
    collapseVertex C arc u = collapseVertex C arc v ↔
      Relation.EqvGen (connector C arc) u v := by
  constructor
  · intro h
    have hu := connector_normalize C arc u
    have hv := connector_normalize C arc v
    rw [h] at hu
    exact .trans _ _ _ hu (.symm _ _ hv)
  · intro h
    induction h with
    | rel x y h =>
        rcases h with ⟨r,j,b,rfl,rfl⟩
        rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem no_outer_vertex_identifications {d k : ℕ} (C : ColoredCover d k)
    {V W : Type*} (arc : Fin d → Bool → V) (u v : Fin C.nLeft × V) :
    Relation.EqvGen (connector (W := W) C arc) (Sum.inl u) (Sum.inl v) ↔ u = v := by
  rw [← collapse_eq_iff_connector_equivalent]
  simp [collapseVertex]

/-! ## A finite physical product graph, including the cut replacement paths

`A + 1` is the inner code duration. The types retain distinct physical edge
identities. The canonical vertices implement exactly the zero-connector
identifications, then add private cut-path internal vertices.
-/

abbrev PhysicalProductVertex {d k : ℕ} (C : ColoredCover d k)
    (V W F : Type*) (A : ℕ) :=
  ((Fin C.nLeft × V) ⊕ (Fin C.nRight × W)) ⊕
    (Fin C.nLeft × F × Fin A)

abbrev PhysicalProductEdge {d k : ℕ} (C : ColoredCover d k)
    (F E : Type*) (A : ℕ) :=
  (Fin C.nLeft × F × Fin (A + 1)) ⊕ (Fin C.nRight × E)

def cutPathVertex {d k : ℕ} (C : ColoredCover d k) {V W F : Type*}
    (cutEndpoint : F → Bool → V) (A : ℕ) (l : Fin C.nLeft) (f : F)
    (p : Fin (A + 2)) : PhysicalProductVertex C V W F A :=
  if h₀ : p.val = 0 then Sum.inl (Sum.inl (l, cutEndpoint f false))
  else if h₁ : p.val = A + 1 then Sum.inl (Sum.inl (l, cutEndpoint f true))
  else Sum.inr (l, f, ⟨p.val - 1, by have := p.isLt; omega⟩)

theorem cutPathVertex_injective {d k : ℕ} (C : ColoredCover d k)
    {V W F : Type*} (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (A : ℕ) (l : Fin C.nLeft) (f : F) :
    Function.Injective (cutPathVertex (W := W) C cutEndpoint A l f) := by
  intro p q h
  apply Fin.ext
  have hf := hcut f
  have hfr := (hcut f).symm
  unfold cutPathVertex at h
  split_ifs at h <;>
    simp_all only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Prod.mk.injEq, Fin.mk.injEq, true_and, and_self,
      not_false_eq_true] <;> omega

def physicalProduct {d k : ℕ} (C : ColoredCover d k) {V W F E : Type*}
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ) :
    EdgeGraph (PhysicalProductVertex C V W F A) (PhysicalProductEdge C F E A) where
  endpoint e b := match e with
    | Sum.inl (l, f, j) => cutPathVertex C cutEndpoint A l f
        (if b then j.succ else j.castSucc)
    | Sum.inr (r, e) => Sum.inl (innerEmbedding C arc r (inner.endpoint e b))
  loopless := by
    rintro (⟨l,f,j⟩ | ⟨r,e⟩) h
    · have h' := cutPathVertex_injective C cutEndpoint hcut A l f h
      have hj := congrArg Fin.val h'
      simp at hj
    · exact mapped_inner_edge_loopless C arc harc inner r e (Sum.inl.inj h)

def physicalOuterTerminal {d k : ℕ} (C : ColoredCover d k)
    {V W F I : Type*} (A : ℕ) (terminal : I → V) (li : Fin C.nLeft × I) :
    PhysicalProductVertex C V W F A := Sum.inl (Sum.inl (li.1, terminal li.2))

theorem physicalOuterTerminal_injective {d k : ℕ} (C : ColoredCover d k)
    {V W F I : Type*} (A : ℕ) (terminal : I → V)
    (ht : Function.Injective terminal) :
    Function.Injective (physicalOuterTerminal (W := W) (F := F) C A terminal) := by
  intro p q h
  apply product_outer_terminals_injective terminal ht
  exact Sum.inl.inj h

def physicalCutEmbedding {d k : ℕ} (C : ColoredCover d k)
    {F E : Type*} (F₂ : Set E) (A : ℕ) :
    ((Fin C.nLeft × F) ⊕ (Fin C.nRight × {e : E // e ∈ F₂})) ↪
      PhysicalProductEdge C F E A where
  toFun e := match e with
    | Sum.inl (l, f) => Sum.inl (l, f, 0)
    | Sum.inr (r, e) => Sum.inr (r, e.val)
  inj' := by
    rintro (⟨l,f⟩ | ⟨r,e⟩) (⟨l',f'⟩ | ⟨r',e'⟩) h <;>
      simp_all [Subtype.ext_iff]

noncomputable def physicalCut {d k : ℕ} (C : ColoredCover d k)
    {F E : Type*} [Fintype F] [Fintype E] (F₂ : Set E) (A : ℕ) :
    Finset (PhysicalProductEdge C F E A) := by
  classical
  exact Finset.univ.map (physicalCutEmbedding (F := F) C F₂ A)

theorem physicalCut_card {d k : ℕ} (C : ColoredCover d k)
    {F E : Type*} [Fintype F] [Fintype E] (F₂ : Set E) (A : ℕ) :
    (physicalCut (F := F) C F₂ A).card =
      C.nLeft * Fintype.card F + C.nRight * Nat.card {e : E // e ∈ F₂} := by
  classical
  simp [physicalCut, Nat.card_eq_fintype_card]

theorem physicalProduct_edge_card {d k : ℕ} (C : ColoredCover d k)
    {F E : Type*} [Fintype F] [Fintype E] (A : ℕ) :
    Fintype.card (PhysicalProductEdge C F E A) =
      (A + 1) * C.nLeft * Fintype.card F + C.nRight * Fintype.card E := by
  simp only [PhysicalProductEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- External published obligation, deliberately NOT an axiom or theorem.
The extra connectedness may be obtained by selecting a connected component;
that component-selection bridge must also be formalized when discharging this.
-/
def HighGirthExistence : Prop :=
  ∀ d k γ : ℕ, 3 ≤ d → 3 ≤ k → 3 ≤ γ →
    ∃ C : ColoredCover d k, C.graph.Connected ∧ C.GirthAtLeast (2 * γ)

/-! ## Exact count and rational-ratio bookkeeping -/

structure Counts where
  k : ℕ
  f : ℕ
  m : ℕ
  cut_pos : 0 < f
  cut_le_edges : f ≤ m

def Counts.R (c : Counts) : ℚ := c.k / c.f
def Counts.U (c : Counts) : ℚ := c.m / c.f

def ceilingTarget (r : ℚ) : ℕ := ⌈r⌉₊

theorem ceilingTarget_ge (r : ℚ) : r ≤ (ceilingTarget r : ℚ) := Nat.le_ceil r

theorem ceilingTarget_at_least_five {r : ℚ} (hr : 5 ≤ r) :
    5 ≤ ceilingTarget r := by
  have h := (ceilingTarget_ge r).trans' hr
  exact_mod_cast h

theorem ratio_amplification {r R₁ R₂ U₁ : ℚ}
    (hr : 0 ≤ r) (hR₁ : 3 * r ≤ R₁) (hR₂ : 0 < R₂)
    (hU₁ : 1 ≤ U₁) (hR₂U : U₁ ≤ R₂) :
    r ≤ R₁ * R₂ / (R₂ + 2 * (U₁ - 1)) := by
  have hd : 0 < R₂ + 2 * (U₁ - 1) := by linarith
  apply (le_div_iff₀ hd).2
  have h₁ := mul_nonneg hr (sub_nonneg.mpr hR₂U)
  have h₂ := mul_nonneg (sub_nonneg.mpr hR₁) (le_of_lt hR₂)
  nlinarith

theorem edge_cut_ratio_lower {a R U V : ℚ}
    (ha : 3 ≤ a) (hR : 0 < R) (hU : 1 ≤ U) (hV : 3 ≤ V) :
    3 ≤ (a * R + 2 * (U - 1) * V) / (R + 2 * (U - 1)) := by
  have hd : 0 < R + 2 * (U - 1) := by linarith
  apply (le_div_iff₀ hd).2
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (le_of_lt hR)
  have h₂ := mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hV)
  nlinarith

theorem actual_count_ratio_identity {k₁ k₂ f₁ f₂ m₁ n₁ n₂ : ℚ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hk₂ : 0 < k₂) (hm₁ : f₁ ≤ m₁)
    (hdegree : n₁ * (2 * (m₁ - f₁)) = n₂ * k₂) :
    (n₁ * k₁) / (n₁ * f₁ + n₂ * f₂) =
    (k₁ / f₁) * (k₂ / f₂) / ((k₂ / f₂) + 2 * ((m₁ / f₁) - 1)) := by
  have htotal : 0 < n₁ * f₁ + n₂ * f₂ := by positivity
  have hU : 1 ≤ m₁ / f₁ := (le_div_iff₀ hf₁).2 (by simpa using hm₁)
  have hden : 0 < k₂ / f₂ + 2 * (m₁ / f₁ - 1) := by positivity
  apply (div_eq_div_iff (ne_of_gt htotal) (ne_of_gt hden)).2
  field_simp [ne_of_gt hf₁, ne_of_gt hf₂]
  linear_combination k₁ * f₂ * hdegree



theorem actual_count_U_identity {a k₂ f₁ f₂ m₁ m₂ n₁ n₂ : ℚ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hk₂ : 0 < k₂) (hm₁ : f₁ ≤ m₁)
    (hdegree : n₁ * (2 * (m₁ - f₁)) = n₂ * k₂) :
    (a * n₁ * f₁ + n₂ * m₂) / (n₁ * f₁ + n₂ * f₂) =
    (a * (k₂ / f₂) + 2 * (m₁ / f₁ - 1) * (m₂ / f₂)) /
      (k₂ / f₂ + 2 * (m₁ / f₁ - 1)) := by
  have htotal : 0 < n₁ * f₁ + n₂ * f₂ := by positivity
  have hU : 1 ≤ m₁ / f₁ := (le_div_iff₀ hf₁).2 (by simpa using hm₁)
  have hden : 0 < k₂ / f₂ + 2 * (m₁ / f₁ - 1) := by positivity
  apply (div_eq_div_iff (ne_of_gt htotal) (ne_of_gt hden)).2
  field_simp [ne_of_gt hf₁, ne_of_gt hf₂]
  linear_combination f₁ * (a * f₂ - m₂) * hdegree

def Counts.base (q : ℕ) : Counts where
  k := q
  f := 1
  m := 2 * q + 1 + 3 * q * (q - 1)
  cut_pos := by omega
  cut_le_edges := by omega

def Counts.product (c₁ c₂ : Counts) (a n₁ n₂ : ℕ)
    (ha : 1 ≤ a) (hn₁ : 0 < n₁) : Counts where
  k := n₁ * c₁.k
  f := n₁ * c₁.f + n₂ * c₂.f
  m := a * n₁ * c₁.f + n₂ * c₂.m
  cut_pos := by have := Nat.mul_pos hn₁ c₁.cut_pos; omega
  cut_le_edges := by
    have h₁ := Nat.mul_le_mul_right (n₁ * c₁.f) ha
    have h₂ := Nat.mul_le_mul_left n₂ c₂.cut_le_edges
    nlinarith

theorem base_counts_ratio {r : ℚ} (hr : 5 ≤ r) :
    r ≤ (Counts.base (ceilingTarget r)).R ∧
    3 ≤ (Counts.base (ceilingTarget r)).U := by
  have hc := ceilingTarget_ge r
  have hq := ceilingTarget_at_least_five hr
  constructor
  · simpa [Counts.base, Counts.R] using hc
  · simp only [Counts.U, Counts.base, Nat.cast_one, div_one, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    have hqc : (5 : ℚ) ≤ ceilingTarget r := by exact_mod_cast hq
    have hh : (0 : ℚ) ≤ 3 * (ceilingTarget r : ℚ) * ((ceilingTarget r - 1 : ℕ) : ℚ) := by positivity
    linarith

abbrev ProductEdge (n₁ f₁ a n₂ m₂ : ℕ) :=
  (Fin n₁ × Fin f₁ × Fin a) ⊕ (Fin n₂ × Fin m₂)

abbrev ProductSession (n₁ k₁ : ℕ) := Fin n₁ × Fin k₁

abbrev ProductCutIdentity (n₁ f₁ n₂ f₂ : ℕ) :=
  (Fin n₁ × Fin f₁) ⊕ (Fin n₂ × Fin f₂)

theorem product_edge_count (n₁ f₁ a n₂ m₂ : ℕ) :
    Fintype.card (ProductEdge n₁ f₁ a n₂ m₂) = a * n₁ * f₁ + n₂ * m₂ := by
  simp only [ProductEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem product_session_count (n₁ k₁ : ℕ) :
    Fintype.card (ProductSession n₁ k₁) = n₁ * k₁ := by simp [ProductSession]

theorem product_cut_count (n₁ f₁ n₂ f₂ : ℕ) :
    Fintype.card (ProductCutIdentity n₁ f₁ n₂ f₂) = n₁ * f₁ + n₂ * f₂ := by
  simp [ProductCutIdentity]

theorem product_counts_R (c₁ c₂ : Counts) (a n₁ n₂ : ℕ)
    (ha : 1 ≤ a) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₂ : 0 < c₂.k)
    (hdegree : n₁ * (2 * (c₁.m - c₁.f)) = n₂ * c₂.k) :
    (c₁.product c₂ a n₁ n₂ ha hn₁).R =
      c₁.R * c₂.R / (c₂.R + 2 * (c₁.U - 1)) := by
  have hd : (n₁ : ℚ) * (2 * ((c₁.m : ℚ) - c₁.f)) = n₂ * c₂.k := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hdegree
    push_cast [Nat.cast_sub c₁.cut_le_edges] at hh
    exact hh
  have h := actual_count_ratio_identity
    (k₁ := (c₁.k : ℚ)) (k₂ := (c₂.k : ℚ))
    (f₁ := (c₁.f : ℚ)) (f₂ := (c₂.f : ℚ)) (m₁ := (c₁.m : ℚ))
    (n₁ := (n₁ : ℚ)) (n₂ := (n₂ : ℚ))
    (by exact_mod_cast c₁.cut_pos) (by exact_mod_cast c₂.cut_pos)
    (by exact_mod_cast hn₁) (by exact_mod_cast hn₂)
    (by exact_mod_cast hk₂) (by exact_mod_cast c₁.cut_le_edges) hd
  simpa [Counts.product, Counts.R, Counts.U] using h

theorem product_counts_target (c₁ c₂ : Counts) (a n₁ n₂ : ℕ)
    (ha : 1 ≤ a) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₂ : 0 < c₂.k)
    (hdegree : n₁ * (2 * (c₁.m - c₁.f)) = n₂ * c₂.k)
    {r : ℚ} (hr : 0 ≤ r) (houter : 3 * r ≤ c₁.R)
    (hinner : max 5 c₁.U ≤ c₂.R) :
    r ≤ (c₁.product c₂ a n₁ n₂ ha hn₁).R := by
  rw [product_counts_R c₁ c₂ a n₁ n₂ ha hn₁ hn₂ hk₂ hdegree]
  apply ratio_amplification hr houter
  · unfold Counts.R
    exact div_pos (by exact_mod_cast hk₂) (by exact_mod_cast c₂.cut_pos)
  · unfold Counts.U
    apply (le_div_iff₀ (show (0 : ℚ) < c₁.f by exact_mod_cast c₁.cut_pos)).2
    simpa using (show (c₁.f : ℚ) ≤ c₁.m by exact_mod_cast c₁.cut_le_edges)
  · exact (le_max_right 5 c₁.U).trans hinner


theorem product_counts_U (c₁ c₂ : Counts) (a n₁ n₂ : ℕ)
    (ha : 1 ≤ a) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₂ : 0 < c₂.k)
    (hdegree : n₁ * (2 * (c₁.m - c₁.f)) = n₂ * c₂.k) :
    (c₁.product c₂ a n₁ n₂ ha hn₁).U =
      ((a : ℚ) * c₂.R + 2 * (c₁.U - 1) * c₂.U) /
        (c₂.R + 2 * (c₁.U - 1)) := by
  have hd : (n₁ : ℚ) * (2 * ((c₁.m : ℚ) - c₁.f)) = n₂ * c₂.k := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hdegree
    push_cast [Nat.cast_sub c₁.cut_le_edges] at hh
    exact hh
  have h := actual_count_U_identity
    (a := (a : ℚ)) (k₂ := (c₂.k : ℚ))
    (f₁ := (c₁.f : ℚ)) (f₂ := (c₂.f : ℚ))
    (m₁ := (c₁.m : ℚ)) (m₂ := (c₂.m : ℚ))
    (n₁ := (n₁ : ℚ)) (n₂ := (n₂ : ℚ))
    (by exact_mod_cast c₁.cut_pos) (by exact_mod_cast c₂.cut_pos)
    (by exact_mod_cast hn₁) (by exact_mod_cast hn₂)
    (by exact_mod_cast hk₂) (by exact_mod_cast c₁.cut_le_edges) hd
  simpa [Counts.product, Counts.R, Counts.U] using h

theorem product_counts_U_lower (c₁ c₂ : Counts) (a n₁ n₂ : ℕ)
    (ha : 3 ≤ a) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₂ : 0 < c₂.k)
    (hdegree : n₁ * (2 * (c₁.m - c₁.f)) = n₂ * c₂.k)
    (hinner : 3 ≤ c₂.U) :
    3 ≤ (c₁.product c₂ a n₁ n₂ (by omega) hn₁).U := by
  rw [product_counts_U c₁ c₂ a n₁ n₂ (by omega) hn₁ hn₂ hk₂ hdegree]
  apply edge_cut_ratio_lower (by exact_mod_cast ha) _ _ hinner
  · exact div_pos (by exact_mod_cast hk₂) (by exact_mod_cast c₂.cut_pos)
  · unfold Counts.U
    apply (le_div_iff₀ (show (0 : ℚ) < c₁.f by exact_mod_cast c₁.cut_pos)).2
    simpa using (show (c₁.f : ℚ) ≤ c₁.m by exact_mod_cast c₁.cut_le_edges)

theorem cover_degree_admissible (c₁ c₂ : Counts)
    (hu : 3 ≤ c₁.U) (hr : 5 ≤ c₂.R) :
    3 ≤ 2 * (c₁.m - c₁.f) ∧ 3 ≤ c₂.k := by
  have hmf : 3 * (c₁.f : ℚ) ≤ c₁.m :=
    (le_div_iff₀ (show (0 : ℚ) < c₁.f by exact_mod_cast c₁.cut_pos)).mp hu
  have hkf : 5 * (c₂.f : ℚ) ≤ c₂.k :=
    (le_div_iff₀ (show (0 : ℚ) < c₂.f by exact_mod_cast c₂.cut_pos)).mp hr
  have hmf' : 3 * c₁.f ≤ c₁.m := by exact_mod_cast hmf
  have hkf' : 5 * c₂.f ≤ c₂.k := by exact_mod_cast hkf
  have := c₁.cut_pos
  have := c₂.cut_pos
  omega

def codeTime (h : ℕ) : ℕ := 3 ^ (2 ^ h)
def deletedDistance (h : ℕ) : ℕ := 5 ^ (2 ^ h)

theorem codeTime_succ (h : ℕ) : codeTime (h + 1) = codeTime h * codeTime h := by
  simp only [codeTime, pow_succ, pow_mul]
  ring

theorem deletedDistance_succ (h : ℕ) :
    deletedDistance (h + 1) = deletedDistance h * deletedDistance h := by
  simp only [deletedDistance, pow_succ, pow_mul]
  ring


theorem codeTime_lower (h : ℕ) : 3 ≤ codeTime h :=
  le_self_pow₀ (by decide) (pow_ne_zero _ (by decide))

theorem deletedDistance_lower (h : ℕ) : 5 ≤ deletedDistance h :=
  le_self_pow₀ (by decide) (pow_ne_zero _ (by decide))

/-- A finite tree of integer count computations and actual colored covers.
This is intentionally not a tree of physical network/code witnesses: deriving
those from the covers is a separate, still unclosed obligation. -/
inductive CountTree : ℕ → Counts → Type
  | base (q : ℕ) : CountTree 0 (Counts.base q)
  | product {h : ℕ} {c₁ c₂ : Counts}
      (outer : CountTree h c₁) (inner : CountTree h c₂)
      (C : ColoredCover (2 * (c₁.m - c₁.f)) c₂.k)
      (connected : C.graph.Connected)
      (girth : C.GirthAtLeast (2 * (deletedDistance h * deletedDistance h))) :
      CountTree (h + 1)
        (c₁.product c₂ (codeTime h) C.nLeft C.nRight
          (by have := codeTime_lower h; omega) C.left_nonempty)

/-- The exact rational-target recursion, with every ceiling and finite integer
count checked. `HighGirthExistence` is visible in the theorem's type. This
theorem does NOT assert that the count tree has been realized by the desired
causal network or satisfies the deleted-distance multiplication theorem. -/
theorem numerical_recursion (hex : HighGirthExistence) :
    ∀ h : ℕ, ∀ r : ℚ, 5 ≤ r →
      ∃ c : Counts, Nonempty (CountTree h c) ∧ r ≤ c.R ∧ 3 ≤ c.U := by
  intro h
  induction h with
  | zero =>
      intro r hr
      exact ⟨Counts.base (ceilingTarget r), ⟨.base _⟩, base_counts_ratio hr⟩
  | succ h ih =>
      intro r hr
      obtain ⟨c₁, ⟨outer⟩, hR₁, hU₁⟩ := ih (3 * r) (by linarith)
      obtain ⟨c₂, ⟨inner⟩, hR₂, hU₂⟩ := ih (max 5 c₁.U) (le_max_left _ _)
      have hR₂five : 5 ≤ c₂.R := (le_max_left _ _).trans hR₂
      obtain ⟨hd, hk⟩ := cover_degree_admissible c₁ c₂ hU₁ hR₂five
      have hb := deletedDistance_lower h
      obtain ⟨C, hconn, hgirth⟩ :=
        hex (2 * (c₁.m - c₁.f)) c₂.k (deletedDistance h * deletedDistance h)
          hd hk (by nlinarith)
      have ha := codeTime_lower h
      have ha' : 1 ≤ codeTime h := by omega
      refine ⟨c₁.product c₂ (codeTime h) C.nLeft C.nRight ha' C.left_nonempty,
        ⟨.product outer inner C hconn hgirth⟩, ?_, ?_⟩
      · exact product_counts_target c₁ c₂ (codeTime h) C.nLeft C.nRight
          ha' C.left_nonempty C.right_nonempty (by omega) C.degree_identity
          (by linarith) hR₁ hR₂
      · exact product_counts_U_lower c₁ c₂ (codeTime h) C.nLeft C.nRight
          ha C.left_nonempty C.right_nonempty (by omega) C.degree_identity hU₂


/-! ## Exact semantic output contract

A witness contains the graph, disjoint terminals, a nonempty physical cut set,
and a concrete causal exact code. Neither count-tree existence nor a numerical
distance field inhabits this type.
-/

structure FiniteInput where
  V : Type
  E : Type
  I : Type
  [verticesFinite : Fintype V]
  [edgesFinite : Fintype E]
  [sessionsFinite : Fintype I]
  [edgesDecidable : DecidableEq E]
  graph : EdgeGraph V E
  terminal : I × Bool → V
  terminals_injective : Function.Injective terminal
  cut : Finset E
  cut_nonempty : cut.Nonempty
  connected : (graph.deleted ∅).Connected
  time : ℕ
  code : CausalBinaryCode graph (fun i => terminal (i, false))
    (fun i => terminal (i, true)) time

attribute [instance] FiniteInput.verticesFinite FiniteInput.edgesFinite
  FiniteInput.sessionsFinite FiniteInput.edgesDecidable

def FiniteInput.HasParameters (D : FiniteInput) (h : ℕ) (r : ℚ) : Prop :=
  D.time ≤ codeTime h ∧
  D.graph.OwnPairDistanceAtLeast (↑D.cut) (fun i => D.terminal (i, false))
    (fun i => D.terminal (i, true)) (deletedDistance h) ∧
  r ≤ (Fintype.card D.I : ℚ) / D.cut.card

noncomputable def baseInput (q : ℕ) : FiniteInput where
  V := BaseVertex q
  E := BaseEdge q
  I := Fin q
  graph := baseGraph q
  terminal := fun p => Sum.inl p
  terminals_injective := base_terminals_injective q
  cut := {centralEdge}
  cut_nonempty := Finset.singleton_nonempty _
  connected := base_connected q
  time := 3
  code := baseCode q

theorem baseInput_hasParameters (r : ℚ) :
    (baseInput (ceilingTarget r)).HasParameters 0 r := by
  unfold FiniteInput.HasParameters
  dsimp only [baseInput]
  constructor
  · norm_num [codeTime]
  constructor
  · change (baseGraph (ceilingTarget r)).OwnPairDistanceAtLeast
      (↑({centralEdge} : Finset (BaseEdge (ceilingTarget r)))) baseSource baseSink 5
    convert base_deleted_distance_lower (ceilingTarget r) using 1
    ext e
    simp [baseCut, centralEdge]
  · change r ≤ (Fintype.card (Fin (ceilingTarget r)) : ℚ) /
      ({centralEdge} : Finset (BaseEdge (ceilingTarget r))).card
    simpa only [Fintype.card_fin, Finset.card_singleton, Nat.cast_one, div_one]
      using ceilingTarget_ge r

/-- The remaining semantic family goal, not declared as an axiom and not proved
by `numerical_recursion`. -/
def FullFamilyExistence : Prop :=
  ∀ h : ℕ, ∀ r : ℚ, 5 ≤ r → ∃ D : FiniteInput, D.HasParameters h r

theorem h3_values : codeTime 3 = 6561 ∧ deletedDistance 3 = 390625 := by
  norm_num [codeTime, deletedDistance]

theorem h3_slack : 390625 - 24 * (2 * codeTime 3) = 75697 := by
  norm_num [codeTime]

theorem h3_metric_conditions {L g f k : ℕ}
    (hf : 0 < f) (hL : L ≤ 12 * (2 * codeTime 3))
    (hg : g ≤ 12 * (2 * codeTime 3) * f)
    (hk : deletedDistance 3 * f ≤ k) :
    2 * L < deletedDistance 3 ∧ 2 * g < k := by
  norm_num [codeTime, deletedDistance] at *
  constructor <;> omega

end LiLi.InputFamily
