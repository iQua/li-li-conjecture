import Generalizations.Code.CausalSymbolCode
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic

/-!
# Leaf capacity for arbitrary deterministic local symbol functions

The proof uses the explicit encoder/decoder domains of CausalSymbolCode.
It covers nonlinear local functions and arbitrary field-linear coefficients,
with a fixed schedule and one total symbol per physical edge per round.
A distinguished zero symbol only fills empty transcript and unused input slots.
-/

namespace LiLi.Generalizations.Audit.SymbolLeafCapacity

open LiLi.InputFamily LiLi.Generalizations.Code

variable {A : Type*}

section CausalCut

variable {V E I : Type*} {G : EdgeGraph V E}
  {source sink : I → V} {T : ℕ}
  (C : CausalSymbolCode G source sink T A)
  (leaf : V) (cut : E)
  (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
  (x y : I → A)
  (outside : ∀ i, source i ≠ leaf → x i = y i)
  (transcript : ∀ e, C.edge e = cut → C.payload e x = C.payload e y)

include sole outside transcript in
theorem outside_payload_equal : ∀ e, G.endpoint (C.edge e) (C.direction e) ≠ leaf →
    C.payload e x = C.payload e y := by
  have main : ∀ n, ∀ e, (C.time e).val = n →
      G.endpoint (C.edge e) (C.direction e) ≠ leaf → C.payload e x = C.payload e y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he hout
      apply C.payload_congr e x y
      · intro i hi
        exact outside i (by rw [hi]; exact hout)
      · intro p _ hp
        by_cases hs : G.endpoint (C.edge p) (C.direction p) = leaf
        · exact transcript p (sole _ _ hs)
        · exact ih (C.time p).val (by omega) p rfl hs
  intro e he
  exact main (C.time e).val e rfl he

include sole outside transcript in
theorem outside_received_equal (e : Fin C.eventCount)
    (_hrecv : G.endpoint (C.edge e) (!(C.direction e)) ≠ leaf) :
    C.payload e x = C.payload e y := by
  by_cases hs : G.endpoint (C.edge e) (C.direction e) = leaf
  · exact transcript e (sole _ _ hs)
  · exact outside_payload_equal C leaf cut sole x y outside transcript e hs

include sole outside transcript in
theorem outside_decoder_equal (i : I) (hout : sink i ≠ leaf) : x i = y i := by
  apply C.decoded_input_eq i x y
  · intro j hj
    exact outside j (by rw [hj]; exact hout)
  · intro e he
    exact outside_received_equal C leaf cut sole x y outside transcript e
      (by rw [he]; exact hout)

end CausalCut

section TranscriptPacking

variable [Zero A]
variable {V E I : Type*} {G : EdgeGraph V E}
  {source sink : I → V} {T : ℕ}
  (C : CausalSymbolCode G source sink T A) (cut : E)

/- One symbol for each round, independent of which direction uses the edge. -/
noncomputable def packedTranscript (x : I → A) (t : Fin T) : A := by
  classical
  exact if h : ∃ e, C.edge e = cut ∧ C.time e = t then C.payload h.choose x else 0

theorem packedTranscript_event (x : I → A) (e : Fin C.eventCount)
    (he : C.edge e = cut) :
    packedTranscript C cut x (C.time e) = C.payload e x := by
  classical
  have hh : ∃ p, C.edge p = cut ∧ C.time p = C.time e := ⟨e,he,rfl⟩
  rw [packedTranscript, dite_eq_left hh]
  have hp : hh.choose = e :=
    C.shared (Prod.ext hh.choose_spec.2 (hh.choose_spec.1.trans he.symm))
  rw [hp]

end TranscriptPacking

section InformationBound

variable [Zero A]
variable {V E I : Type*} {G : EdgeGraph V E}
  {source sink : I → V} {T B : ℕ}
  (C : CausalSymbolCode G source sink T A)
  (leaf : V) (cut : E) (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
  (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
  (away : ∀ b, sink (select b) ≠ leaf)

noncomputable def inputFor (X : Fin B → A) (i : I) : A := by
  classical
  exact if h : ∃ b, select b = i then X h.choose else 0

@[simp] theorem inputFor_selected (X : Fin B → A) (b : Fin B) :
    inputFor select X (select b) = X b := by
  classical
  have h : ∃ p, select p = select b := ⟨b,rfl⟩
  rw [inputFor, dite_eq_left h]
  rw [select.injective h.choose_spec]

include at_leaf in
theorem inputFor_outside (X Y : Fin B → A) (i : I) (hi : source i ≠ leaf) :
    inputFor select X i = inputFor select Y i := by
  classical
  have h : ¬∃ b, select b = i := by
    rintro ⟨b,hb⟩
    exact hi (hb ▸ at_leaf b)
  simp [inputFor,h]

include sole at_leaf away in
theorem transcript_injective : Function.Injective
    (fun X : Fin B → A => packedTranscript C cut (inputFor select X)) := by
  intro X Y h
  have ht : ∀ e, C.edge e = cut →
      C.payload e (inputFor select X) = C.payload e (inputFor select Y) := by
    intro e he
    have heq := congrFun h (C.time e)
    simpa only [packedTranscript_event C cut _ e he] using heq
  funext b
  have he := outside_decoder_equal C leaf cut sole (inputFor select X) (inputFor select Y)
    (inputFor_outside leaf select at_leaf X Y) ht (select b) (away b)
  simpa only [inputFor_selected] using he

/- Alphabet-normalized capacity derived from causal local functions.
No linearity or commutative-group assumption is used. -/
include C sole at_leaf away in
theorem source_leaf_bound [Fintype A] [Nontrivial A] : B ≤ T := by
  have h := Fintype.card_le_of_injective _
    (transcript_injective C leaf cut sole select at_leaf away)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := A))).mp h

end InformationBound

section MacroSession

variable [Zero A] [Fintype A] [Nontrivial A]
variable {V E : Type*} {G : EdgeGraph V E} {K B T : ℕ}
variable (source sink : Fin K → V)
variable (C : CausalSymbolCode G
  (fun i : Fin B × Fin K => source i.2)
  (fun i : Fin B × Fin K => sink i.2) T A)

/- B symbols of one chosen macro-session are charged to its source leaf. -/
include C in
theorem block_symbols_le_duration (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = source j → e = cut)
    (away : sink j ≠ source j) : B ≤ T := by
  let select : Fin B ↪ (Fin B × Fin K) :=
    ⟨fun b => (b,j), fun b c h => congrArg Prod.fst h⟩
  exact source_leaf_bound C (source j) cut sole select
    (fun _ => rfl) (fun _ => away)

/- Zero-duration degenerate codes contribute only the real rate zero. -/
include C in
theorem block_rate_le_one (j : Fin K) (cut : E)
    (sole : ∀ e b, G.endpoint e b = source j → e = cut)
    (away : sink j ≠ source j) : (B : ℝ) / T ≤ 1 := by
  have h := block_symbols_le_duration source sink C j cut sole away
  by_cases hT : T = 0
  · simp [hT]
  · apply (div_le_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero hT)).mpr
    exact_mod_cast h

end MacroSession

#print axioms outside_payload_equal
#print axioms source_leaf_bound
#print axioms block_rate_le_one

end LiLi.Generalizations.Audit.SymbolLeafCapacity

