import Further.ArbitraryFieldCapacity

/-!
# A strictly smaller finite-block leaf bound

When no edge joins a source leaf directly to the demanded sink, its final-round
transmission cannot influence the sink. The transcript has at most T-1 useful
symbols. This proves a strict finite-block rate bound, not merely a supremum.
-/

namespace LiLi.Further.StrictLeafCapacity

open LiLi.InputFamily LiLi.Generalizations.Code LiLi.Generalizations.Audit
open SymbolLeafCapacity

variable {A V E I : Type*} {G : EdgeGraph V E}
  {source sink : I → V} {T B : ℕ}

/-- Only the source-edge transcript before the final round can affect outside senders. -/
theorem outside_payload_equal (C : CausalSymbolCode G source sink T A)
    (leaf : V) (cut : E)
    (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
    (x y : I → A)
    (outside : ∀ i, source i ≠ leaf → x i = y i)
    (transcript : ∀ e, C.edge e = cut → (C.time e).val < T-1 →
      C.payload e x = C.payload e y) :
    ∀ e, G.endpoint (C.edge e) (C.direction e) ≠ leaf →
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
        · apply transcript p (sole _ _ hs)
          have := (C.time e).isLt
          omega
        · exact ih (C.time p).val (by omega) p rfl hs
  intro e he
  exact main (C.time e).val e rfl he

/-- The receiver has no direct source-leaf edge, so its entire local view is fixed. -/
theorem outside_decoder_equal (C : CausalSymbolCode G source sink T A)
    (leaf : V) (cut : E)
    (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
    (x y : I → A)
    (outside : ∀ j, source j ≠ leaf → x j = y j)
    (transcript : ∀ e, C.edge e = cut → (C.time e).val < T-1 →
      C.payload e x = C.payload e y)
    (i : I) (away : sink i ≠ leaf)
    (remote : ∀ e b, G.endpoint e b = leaf → G.endpoint e (!b) ≠ sink i) :
    x i = y i := by
  apply C.decoded_input_eq i x y
  · intro j hj
    exact outside j (by rw [hj]; exact away)
  · intro e he
    apply outside_payload_equal C leaf cut sole x y outside transcript e
    intro hs
    exact remote (C.edge e) (C.direction e) hs he

variable [Zero A]

/-- A physical edge contributes at most one symbol per useful round, in either direction. -/
noncomputable def earlyTranscript (C : CausalSymbolCode G source sink T A)
    (cut : E) (x : I → A) (t : Fin (T-1)) : A :=
  packedTranscript C cut x ⟨t.val,lt_of_lt_of_le t.isLt (Nat.sub_le T 1)⟩

theorem earlyTranscript_event (C : CausalSymbolCode G source sink T A)
    (cut : E) (x : I → A) (e : Fin C.eventCount)
    (he : C.edge e = cut) (ht : (C.time e).val < T-1) :
    earlyTranscript C cut x ⟨(C.time e).val,ht⟩ = C.payload e x := by
  simpa only [earlyTranscript, Fin.eta] using packedTranscript_event C cut x e he

theorem early_transcript_injective (C : CausalSymbolCode G source sink T A)
    (leaf : V) (cut : E) (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
    (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
    (away : ∀ b, sink (select b) ≠ leaf)
    (remote : ∀ i e b, G.endpoint e b = leaf → G.endpoint e (!b) ≠ sink (select i)) :
    Function.Injective (fun X : Fin B → A => earlyTranscript C cut (inputFor select X)) := by
  intro X Y h
  have ht : ∀ e, C.edge e = cut → (C.time e).val < T-1 →
      C.payload e (inputFor select X) = C.payload e (inputFor select Y) := by
    intro e he ht
    have heq := congrFun h ⟨(C.time e).val,ht⟩
    simpa only [earlyTranscript_event C cut _ e he ht] using heq
  funext b
  have he := outside_decoder_equal C leaf cut sole (inputFor select X) (inputFor select Y)
    (inputFor_outside leaf select at_leaf X Y) ht (select b) (away b) (remote b)
  simpa only [inputFor_selected] using he

/-- Strict finite-block upper bound for every deterministic nontrivial finite alphabet. -/
theorem source_leaf_bound [Fintype A] [Nontrivial A]
    (C : CausalSymbolCode G source sink T A)
    (leaf : V) (cut : E) (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
    (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
    (away : ∀ b, sink (select b) ≠ leaf)
    (remote : ∀ i e b, G.endpoint e b = leaf → G.endpoint e (!b) ≠ sink (select i)) :
    B ≤ T-1 := by
  have h := Fintype.card_le_of_injective _
    (early_transcript_injective C leaf cut sole select at_leaf away remote)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := A))).mp h

end LiLi.Further.StrictLeafCapacity

namespace LiLi.Further.StrictLeafCapacity

open LiLi.InputFamily LiLi.Generalizations.Code LiLi.Generalizations.Audit
open SymbolLeafCapacity

variable {V E I F : Type*} [Field F] {G : EdgeGraph V E}
  {source sink : I → V} {T B : ℕ}

noncomputable def earlyTranscriptLinear (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) (cut : E) : (I → F) →ₗ[F] (Fin (T-1) → F) :=
  (LinearMap.pi fun t : Fin (T-1) =>
    (LinearMap.proj ⟨t.val,lt_of_lt_of_le t.isLt (Nat.sub_le T 1)⟩ :
      (Fin T → F) →ₗ[F] F)).comp
    (ArbitraryFieldCapacity.packedTranscriptLinear C hC cut)

@[simp] theorem earlyTranscriptLinear_apply (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) (cut : E) (x : I → F) :
    earlyTranscriptLinear C hC cut x = earlyTranscript C cut x := by
  funext t
  simp [earlyTranscriptLinear, earlyTranscript]

/-- The same strict bound holds over arbitrary fields by finite-dimensional rank. -/
theorem source_leaf_field_bound (C : CausalSymbolCode G source sink T F)
    (hC : C.IsFieldLinear) (leaf : V) (cut : E)
    (sole : ∀ e b, G.endpoint e b = leaf → e = cut)
    (select : Fin B ↪ I) (at_leaf : ∀ b, source (select b) = leaf)
    (away : ∀ b, sink (select b) ≠ leaf)
    (remote : ∀ i e b, G.endpoint e b = leaf → G.endpoint e (!b) ≠ sink (select i)) :
    B ≤ T-1 := by
  let L : (Fin B → F) →ₗ[F] (Fin (T-1) → F) :=
    (earlyTranscriptLinear C hC cut).comp (ArbitraryFieldCapacity.inputForLinear select)
  have hL : Function.Injective L := by
    intro X Y hXY
    apply early_transcript_injective C leaf cut sole select at_leaf away remote
    simpa only [L, LinearMap.comp_apply, ArbitraryFieldCapacity.inputForLinear_apply,
      earlyTranscriptLinear_apply] using hXY
  have h := LinearMap.finrank_le_finrank_of_injective hL
  simpa using h

/-- The scalar graph's private-endpoint invariant excludes every terminal-terminal edge. -/
theorem scalar_terminal_notAdjacent (S : LiLi.Generalizations.BGS.ScalarInstance)
    (i j : Fin S.k) (e : Fin S.m) (b : Bool)
    (h : S.graph.endpoint e b = Sum.inl (i,false)) :
    S.graph.endpoint e (!b) ≠ Sum.inl (j,true) := by
  intro ht
  obtain ⟨a,w,ha⟩ := S.privateEnd e
  cases a <;> cases b <;> simp_all

end LiLi.Further.StrictLeafCapacity

namespace LiLi.Further.StrictLeafCapacity

open LiLi.Generalizations.Code LiLi.Generalizations.Audit
open VectorThroughput

variable {A : Type*} [Zero A] [Fintype A] [Nontrivial A]

/-- No coordinate of any finite nonlinear finite-alphabet protocol reaches one. -/
theorem scalar_vectorSymbolRates_lt_one (S : LiLi.Generalizations.BGS.ScalarInstance)
    {r : Fin S.k → ℝ}
    (hr : r ∈ vectorSymbolRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) A) :
    ∀ i, r i < 1 := by
  obtain ⟨lengths,T,C,hr⟩ := hr
  intro i
  rw [hr i]
  let select : Fin (lengths i) ↪ (Σ j : Fin S.k, Fin (lengths j)) :=
    ⟨fun b => ⟨i,b⟩,fun a b h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hb := source_leaf_bound C (Sum.inl (i,false)) (S.sourceCut i) (S.sourceCut_sole i)
    select (fun _ => rfl) (fun _ => S.terminal_away i)
    (fun _ e b h => scalar_terminal_notAdjacent S i i e b h)
  by_cases hT : T = 0
  · simp [hT]
  · apply (div_lt_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero hT)).mpr
    exact_mod_cast (show lengths i < T by omega)

variable {F : Type*} [Field F]

/-- No coordinate of any finite field-linear protocol reaches one, over any field. -/
theorem scalar_vectorFieldLinearRates_lt_one (S : LiLi.Generalizations.BGS.ScalarInstance)
    {r : Fin S.k → ℝ}
    (hr : r ∈ vectorFieldLinearRates S.graph
      (fun i => Sum.inl (i,false)) (fun i => Sum.inl (i,true)) F) :
    ∀ i, r i < 1 := by
  obtain ⟨lengths,T,C,hC,hr⟩ := hr
  intro i
  rw [hr i]
  let select : Fin (lengths i) ↪ (Σ j : Fin S.k, Fin (lengths j)) :=
    ⟨fun b => ⟨i,b⟩,fun a b h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hb := source_leaf_field_bound C hC (Sum.inl (i,false))
    (S.sourceCut i) (S.sourceCut_sole i)
    select (fun _ => rfl) (fun _ => S.terminal_away i)
    (fun _ e b h => scalar_terminal_notAdjacent S i i e b h)
  by_cases hT : T = 0
  · simp [hT]
  · apply (div_lt_one (show (0 : ℝ) < T by exact_mod_cast Nat.pos_of_ne_zero hT)).mpr
    exact_mod_cast (show lengths i < T by omega)

#print axioms source_leaf_bound
#print axioms source_leaf_field_bound
#print axioms scalar_vectorSymbolRates_lt_one
#print axioms scalar_vectorFieldLinearRates_lt_one

end LiLi.Further.StrictLeafCapacity
