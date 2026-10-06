import Generalizations.Code.IntegralCausalCode
import Generalizations.Code.IntegralBlockProtocol
import Mathlib.Data.Fintype.EquivFin

/-!
The source-leaf capacity bound for actual finite exact integral codes evaluated
over arbitrary nontrivial finite abelian group alphabets.
Transcript dependence is proved from chronological local encoding and decoding;
it is not supplied as an assumed cut condition.
-/
namespace LiLi.Generalizations.Audit.IntegralLeafCapacity
open LiLi.InputFamily LiLi.Generalizations.Code
open scoped BigOperators

variable {A : Type*} [AddCommGroup A]

section CausalCut
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T)
  (leaf : V) (cut : E)
  (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
  (x y : I → A)
  (outside : ∀ i, source i ≠ leaf → x i = y i)
  (transcript : ∀ e, C.edge e = cut → C.value e x = C.value e y)

/- All computations strictly outside the leaf depend only on outside inputs
and the actual traffic crossing its sole incident edge. -/
include sole outside transcript in
theorem outside_payload_equal : ∀ e, G.endpoint (C.edge e) (C.direction e) ≠ leaf →
    C.value e x = C.value e y := by
  have main : ∀ n, ∀ e, (C.time e).val = n →
      G.endpoint (C.edge e) (C.direction e) ≠ leaf → C.value e x = C.value e y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he hout
      rw [C.value_equation e x, C.value_equation e y]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        by_cases hc : C.sourceCoeff e i = 0
        · simp [hc]
        · have hs := C.source_local e i hc
          rw [outside i (by rw [hs]; exact hout)]
      · apply Finset.sum_congr rfl
        intro p hp
        by_cases hc : C.predecessorCoeff e p = 0
        · simp [hc]
        · have hl := C.predecessor_local e p hc
          by_cases hs : G.endpoint (C.edge p) (C.direction p) = leaf
          · rw [transcript p (sole _ _ hs)]
          · rw [ih (C.time p).val (by omega) p rfl hs]
  intro e he
  exact main (C.time e).val e rfl he

include sole outside transcript in
theorem outside_received_equal (e : Fin C.eventCount)
    (_hrecv : G.endpoint (C.edge e) (!(C.direction e)) ≠ leaf) :
    C.value e x = C.value e y := by
  by_cases hs : G.endpoint (C.edge e) (C.direction e) = leaf
  · exact transcript e (sole _ _ hs)
  · exact outside_payload_equal C leaf cut sole x y outside transcript e hs

/- A demanded input recovered outside the leaf is determined by that transcript. -/
include sole outside transcript in
theorem outside_decoder_equal (i : I) (hout : sink i ≠ leaf) : x i = y i := by
  calc
    x i = (∑ j, C.decoderSourceCoeff i j • x j) +
        ∑ e, C.decoderEventCoeff i e • C.value e x := (C.exact_decoder i x).symm
    _ = (∑ j, C.decoderSourceCoeff i j • y j) +
        ∑ e, C.decoderEventCoeff i e • C.value e y := by
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        by_cases hc : C.decoderSourceCoeff i j = 0
        · simp [hc]
        · have hs := C.decoder_source_local i j hc
          rw [outside j (by rw [hs]; exact hout)]
      · apply Finset.sum_congr rfl
        intro e he
        by_cases hc : C.decoderEventCoeff i e = 0
        · simp [hc]
        · have hr := C.decoder_event_local i e hc
          rw [outside_received_equal C leaf cut sole x y outside transcript e (by rw [hr]; exact hout)]
    _ = y i := C.exact_decoder i y

end CausalCut

section TranscriptPacking
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalIntegralCode G source sink T) (cut : E)

/- One fixed alphabet-symbol slot per round records all traffic, in either direction,
across the shared-capacity leaf edge. Empty slots carry a fixed zero. -/
noncomputable def packedTranscript (x : I → A) (t : Fin T) : A := by
  classical
  exact if h : ∃ e, C.edge e = cut ∧ C.time e = t then C.value h.choose x else 0

theorem packedTranscript_event (x : I → A) (e : Fin C.eventCount) (he : C.edge e = cut) :
    packedTranscript C cut x (C.time e) = C.value e x := by
  classical
  have hh : ∃ p, C.edge p = cut ∧ C.time p = C.time e := ⟨e,he,rfl⟩
  rw [packedTranscript, dite_eq_left hh]
  have hp : hh.choose = e := C.shared (Prod.ext hh.choose_spec.2 (hh.choose_spec.1.trans he.symm))
  rw [hp]

end TranscriptPacking

section InformationBound
variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T B : ℕ}
  (C : CausalIntegralCode G source sink T)
  (leaf : V) (cut : E) (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
  (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
  (away : ∀ b, sink (select b) ≠ leaf)

/- The selected B independent alphabet symbols vary arbitrarily; every other input is fixed. -/
noncomputable def inputFor (X : Fin B → A) (i : I) : A := by
  classical
  exact if h : ∃ b, select b = i then X h.choose else 0

omit [Fintype I] in
@[simp] theorem inputFor_selected (X : Fin B → A) (b : Fin B) :
    inputFor select X (select b) = X b := by
  classical
  have h : ∃ p, select p = select b := ⟨b,rfl⟩
  rw [inputFor, dite_eq_left h]
  rw [select.injective h.choose_spec]

omit [Fintype I] in
include at_leaf in
theorem inputFor_outside (X Y : Fin B → A) (i : I) (hi : source i ≠ leaf) :
    inputFor select X i = inputFor select Y i := by
  classical
  have h : ¬∃ b, select b = i := by
    rintro ⟨b,hb⟩
    exact hi (hb ▸ at_leaf b)
  simp [inputFor,h]

/- Exact decoding forces injection into the T alphabet-symbol transcript slots. -/
include C sole at_leaf away in
theorem transcript_injective : Function.Injective
    (fun X : Fin B → A => packedTranscript C cut (inputFor select X)) := by
  intro X Y h
  have ht : ∀ e, C.edge e = cut →
      C.value e (inputFor select X) = C.value e (inputFor select Y) := by
    intro e he
    have heq := congrFun h (C.time e)
    simpa only [packedTranscript_event C cut _ e he] using heq
  funext b
  have he := outside_decoder_equal C leaf cut sole (inputFor select X) (inputFor select Y)
    (inputFor_outside leaf select at_leaf X Y) ht (select b) (away b)
  simpa only [inputFor_selected] using he

/- Source-leaf upper bound derived from local causality, shared capacity,
independent input choices, exact decoding and finite cardinality. -/
include C sole at_leaf away in
theorem source_leaf_bound [Fintype A] [Nontrivial A] : B ≤ T := by
  have h := Fintype.card_le_of_injective _
    (transcript_injective (A := A) C leaf cut sole select at_leaf away)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := A))).mp h

end InformationBound

#print axioms outside_payload_equal
#print axioms source_leaf_bound

section BlockApplication

variable {V E : Type*} {G : EdgeGraph V E} {K B T : ℕ}
variable [Fintype A] [Nontrivial A]

/- The bound applies to B symbols of one macro-session, not to B*K separately
counted routing commodities. -/
include A in
theorem block_symbols_le_duration (P : IntegralBlockProtocol G K B T)
    (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = P.sessionSource j → e = cut) : B ≤ T := by
  let select : Fin B ↪ (Fin B × Fin K) :=
    ⟨fun b => (b,j), fun b c h => congrArg Prod.fst h⟩
  exact source_leaf_bound (A := A) P.code (P.sessionSource j) cut sole
    select (fun _ => rfl) (fun _ => (P.source_ne_sink j j).symm)

include A in
theorem block_rate_le_one (P : IntegralBlockProtocol G K B T)
    (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = P.sessionSource j → e = cut) : P.rate ≤ 1 := by
  have h := block_symbols_le_duration (A := A) P j cut sole
  unfold IntegralBlockProtocol.rate
  apply (div_le_one (show (0 : ℚ) < T by exact_mod_cast P.duration_pos)).mpr
  exact_mod_cast h

end BlockApplication

#print axioms block_symbols_le_duration
#print axioms block_rate_le_one

end LiLi.Generalizations.Audit.IntegralLeafCapacity
