import WireCode

/-!
The source-leaf capacity bound for actual finite exact binary-linear codes.
Transcript dependence is proved from chronological local encoding and decoding;
it is not supplied as an assumed cut condition.
-/
namespace LiLi.LeafCapacity
open LiLi.InputFamily LiLi.WireNetwork
open scoped BigOperators

section CausalCut
variable {V E I : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)
  (leaf : V) (cut : E)
  (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
  (x y : I → Bit)
  (outside : ∀ i, source i ≠ leaf → x i = y i)
  (transcript : ∀ e, C.edge e = cut → C.payload e x = C.payload e y)

/- All computations strictly outside the leaf depend only on outside inputs
and the actual traffic crossing its sole incident edge. -/
include sole outside transcript in
theorem outside_payload_equal : ∀ e, G.endpoint (C.edge e) (C.direction e) ≠ leaf →
    C.payload e x = C.payload e y := by
  have main : ∀ n, ∀ e, (C.time e).val = n →
      G.endpoint (C.edge e) (C.direction e) ≠ leaf → C.payload e x = C.payload e y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he hout
      rw [C.payload_equation e x, C.payload_equation e y]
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
    C.payload e x = C.payload e y := by
  by_cases hs : G.endpoint (C.edge e) (C.direction e) = leaf
  · exact transcript e (sole _ _ hs)
  · exact outside_payload_equal C leaf cut sole x y outside transcript e hs

/- A demanded input recovered outside the leaf is determined by that transcript. -/
include sole outside transcript in
theorem outside_decoder_equal (i : I) (hout : sink i ≠ leaf) : x i = y i := by
  calc
    x i = (∑ j, C.decoderSourceCoeff i j * x j) +
        ∑ e, C.decoderEventCoeff i e * C.payload e x := (C.exact_decoder i x).symm
    _ = (∑ j, C.decoderSourceCoeff i j * y j) +
        ∑ e, C.decoderEventCoeff i e * C.payload e y := by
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
variable {V E I : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T) (hShared : C.SharedCapacity) (cut : E)

/- One fixed binary slot per round records all traffic, in either direction,
across the shared-capacity leaf edge. Empty slots carry a fixed zero. -/
noncomputable def packedTranscript (x : I → Bit) (t : Fin T) : Bit := by
  classical
  exact if h : ∃ e, C.edge e = cut ∧ C.time e = t then C.payload h.choose x else 0

include hShared in
theorem packedTranscript_event (x : I → Bit) (e : Fin C.eventCount) (he : C.edge e = cut) :
    packedTranscript C cut x (C.time e) = C.payload e x := by
  classical
  have hh : ∃ p, C.edge p = cut ∧ C.time p = C.time e := ⟨e,he,rfl⟩
  rw [packedTranscript, dif_pos hh]
  have hp : hh.choose = e := hShared (Prod.ext hh.choose_spec.2 (hh.choose_spec.1.trans he.symm))
  rw [hp]

end TranscriptPacking

section InformationBound
variable {V E I : Type*} [Fintype I]
  {G : EdgeGraph V E} {source sink : I → V} {T B : ℕ}
  (C : CausalBinaryCode G source sink T) (hShared : C.SharedCapacity)
  (leaf : V) (cut : E) (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
  (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
  (away : ∀ b, sink (select b) ≠ leaf)

/- The selected B independent bits vary arbitrarily; every other input is fixed. -/
noncomputable def inputFor (X : Fin B → Bit) (i : I) : Bit := by
  classical
  exact if h : ∃ b, select b = i then X h.choose else 0

@[simp] theorem inputFor_selected (X : Fin B → Bit) (b : Fin B) :
    inputFor select X (select b) = X b := by
  classical
  have h : ∃ p, select p = select b := ⟨b,rfl⟩
  rw [inputFor, dif_pos h]
  rw [select.injective h.choose_spec]

include at_leaf in
theorem inputFor_outside (X Y : Fin B → Bit) (i : I) (hi : source i ≠ leaf) :
    inputFor select X i = inputFor select Y i := by
  classical
  have h : ¬∃ b, select b = i := by
    rintro ⟨b,hb⟩
    exact hi (hb ▸ at_leaf b)
  simp [inputFor,h]

/- Exact decoding forces injection into the T binary transcript slots. -/
include sole at_leaf away hShared in
theorem transcript_injective : Function.Injective
    (fun X : Fin B → Bit => packedTranscript C cut (inputFor select X)) := by
  intro X Y h
  have ht : ∀ e, C.edge e = cut →
      C.payload e (inputFor select X) = C.payload e (inputFor select Y) := by
    intro e he
    have heq := congrFun h (C.time e)
    simpa only [packedTranscript_event C hShared cut _ e he] using heq
  funext b
  have he := outside_decoder_equal C leaf cut sole (inputFor select X) (inputFor select Y)
    (inputFor_outside leaf select at_leaf X Y) ht (select b) (away b)
  simpa only [inputFor_selected] using he

/- Source-leaf upper bound derived from local causality, shared capacity,
independent input choices, exact decoding and finite cardinality. -/
include sole at_leaf away hShared in
theorem source_leaf_bound : B ≤ T := by
  have h := Fintype.card_le_of_injective _
    (transcript_injective C hShared leaf cut sole select at_leaf away)
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end InformationBound

#print axioms outside_payload_equal
#print axioms source_leaf_bound

section WireApplication
variable {N M B duration : ℕ} (W : Circuit N M)

def sourceEdge (r : Fin N) : W.Edge := ⟨r,⟨0,by omega⟩⟩

/-- The sole incident physical wire is constructed, rather than assumed. -/
theorem wire_sole_edge (r : Fin N) (e : W.Edge) (b : Bool)
    (h : (WireCode.graph W).endpoint e b = W.input r) : e = sourceEdge W r := by
  cases b
  · have ht := (W.tail_eq_input_iff e r).mp h
    rcases e with ⟨s,i⟩
    rcases ht with ⟨hs,hi⟩
    change s = r at hs
    subst s
    change (⟨r,i⟩ : W.Edge) = ⟨r,⟨0,by omega⟩⟩
    congr 1
    apply Fin.ext
    exact hi
  · exact (W.head_ne_input e r h).elim

/-- Any exact shared-capacity binary-linear B-bit protocol on these terminals
is bounded by the source-leaf cut, regardless of its encoding choices. -/
theorem any_wire_block_bound (P : Equiv.Perm (Fin N)) (r : Fin N)
    (D : CausalBinaryCode (WireCode.graph W) (WireCode.source W B)
      (WireCode.sink W B P) duration) (hShared : D.SharedCapacity) : B ≤ duration := by
  let select : Fin B ↪ WireCode.Input (N := N) B :=
    ⟨fun b => (b,r),fun b c h => congrArg Prod.fst h⟩
  exact source_leaf_bound D hShared (W.input r) (sourceEdge W r) (wire_sole_edge W r)
    select (fun _ => rfl) (fun _ => (W.input_ne_output r (P r)).symm)

theorem any_wire_block_rate_le_one (P : Equiv.Perm (Fin N)) (r : Fin N)
    (D : CausalBinaryCode (WireCode.graph W) (WireCode.source W B)
      (WireCode.sink W B P) duration) (hShared : D.SharedCapacity) :
    (B : ℚ) / duration ≤ 1 := by
  by_cases hz : duration = 0
  · simp [hz]
  · have hp : (0 : ℚ) < duration := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (div_le_one hp).2
    exact_mod_cast any_wire_block_bound W P r D hShared

end WireApplication

#print axioms any_wire_block_bound
#print axioms any_wire_block_rate_le_one

end LiLi.LeafCapacity
