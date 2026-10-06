import InputFamilyConnected
import InputNormalization
import HighGirth
import InputFamilyTreeBridge

/-!
# Actual finite product records and recursive-family bookkeeping

The product record contains the concrete graph, actual cut set, connectedness,
disjoint terminals and the actual composed causal code. The distance field is
not assumed here; the separate arbitrary-path theorem must supply it before a
full recursive-family existence result can be derived.
-/

namespace LiLi.InputFamily

namespace CausalBinaryCode

def padTime {V E I : Type*} [Fintype I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (T' : ℕ) (hT : T ≤ T') :
    CausalBinaryCode G source sink T' where
  eventCount := C.eventCount
  time e := Fin.castLE hT (C.time e)
  edge := C.edge
  direction := C.direction
  sourceCoeff := C.sourceCoeff
  predecessorCoeff := C.predecessorCoeff
  payload := C.payload
  source_local := C.source_local
  predecessor_local := C.predecessor_local
  payload_equation := C.payload_equation
  decoderSourceCoeff := C.decoderSourceCoeff
  decoderEventCoeff := C.decoderEventCoeff
  decoder_source_local := C.decoder_source_local
  decoder_event_local := C.decoder_event_local
  exact_decoder := C.exact_decoder
  fullDuplexBudget := by
    intro e p h
    apply C.fullDuplexBudget
    have ht : C.time e = C.time p := Fin.ext (congrArg (fun z => z.1.val) h)
    have he : C.edge e = C.edge p := congrArg (fun z => z.2.1) h
    have hd : C.direction e = C.direction p := congrArg (fun z => z.2.2) h
    simp [ht,he,hd]

theorem padTime_shared {V E I : Type*} [Fintype I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (T' : ℕ) (hT : T ≤ T')
    (hC : C.SharedCapacity) : (C.padTime T' hT).SharedCapacity := by
  intro e p h
  apply hC
  have ht : C.time e = C.time p := Fin.ext (congrArg (fun z => z.1.val) h)
  have he : C.edge e = C.edge p := congrArg Prod.snd h
  exact Prod.ext ht he

end CausalBinaryCode

abbrev FiniteInput.counts (D : FiniteInput) : Counts where
  k := Fintype.card D.I
  f := D.cut.card
  m := Fintype.card D.E
  cut_pos := Finset.card_pos.mpr D.cut_nonempty
  cut_le_edges := Finset.card_le_univ _

noncomputable def actualArcIndex (D : FiniteInput) :
    Fin (2 * (Fintype.card D.E - D.cut.card)) ≃ NoncutArc (D.cut : Set D.E) := by
  classical
  apply Fintype.equivOfCardEq
  simp [NoncutArc,Fintype.card_subtype_compl,Nat.mul_comm]

noncomputable def finiteProduct (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) : FiniteInput := by
  classical
  let A := a₂ - 1
  have hA : A + 1 = a₂ := Nat.sub_add_cancel ha₂
  let arc := directedArc D₁.graph (D₁.cut : Set D₁.E) (actualArcIndex D₁)
  let cutEndpoint : {e : D₁.E // e ∈ D₁.cut} → Bool → D₁.V := fun f => D₁.graph.endpoint f.val
  let G := physicalProduct B arc
    (directedArc_loopless D₁.graph (D₁.cut : Set D₁.E) (actualArcIndex D₁))
    cutEndpoint (fun f => D₁.graph.loopless f.val) (LiLi.InputNormalization.normalizedGraph D₂) A
  let C₁ := D₁.code.padTime a₁ ht₁
  let C₂ := (LiLi.InputNormalization.normalizedCode D₂).padTime (A + 1) (by omega)
  let C := productCode D₁.graph (D₁.cut : Set D₁.E) B (actualArcIndex D₁)
    (LiLi.InputNormalization.normalizedGraph D₂) A a₁
    (fun i => D₁.terminal (i,false)) (fun i => D₁.terminal (i,true)) C₁ C₂
  refine {
    V := PhysicalProductVertex B D₁.V (LiLi.InputNormalization.Other D₂)
      {e : D₁.E // e ∈ D₁.cut} A
    E := PhysicalProductEdge B {e : D₁.E // e ∈ D₁.cut} D₂.E A
    I := Fin B.nLeft × D₁.I
    graph := G
    terminal := fun p => outerHost B A (p.1.1,D₁.terminal (p.1.2,p.2))
    terminals_injective := ?_
    cut := physicalCut B (D₂.cut : Set D₂.E) A
    cut_nonempty := ?_
    connected := physicalProduct_connected D₁.graph (D₁.cut : Set D₁.E) B (actualArcIndex D₁)
      (LiLi.InputNormalization.normalizedGraph D₂) A D₁.connected
      (LiLi.InputNormalization.normalized_connected D₂) hB
    time := a₁ * a₂
    code := C.padTime (a₁ * a₂) (by rw [hA]) }
  · rintro ⟨⟨l,i⟩,b⟩ ⟨⟨l',i'⟩,b'⟩ h
    simp only [outerHost, Sum.inl.injEq, Prod.mk.injEq] at h
    have hi := D₁.terminals_injective h.2
    simp only [Prod.mk.injEq] at hi
    simp [h.1,hi.1,hi.2]
  · obtain ⟨f,hf⟩ := D₁.cut_nonempty
    refine ⟨Sum.inl (⟨0,B.left_nonempty⟩,⟨f,hf⟩,0), ?_⟩
    unfold physicalCut
    apply Finset.mem_map.mpr
    refine ⟨Sum.inl (⟨0,B.left_nonempty⟩,⟨f,hf⟩), ?_, rfl⟩
    simp only [Finset.mem_univ]

@[simp] theorem finiteProduct_time (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) :
    (finiteProduct D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB).time = a₁ * a₂ := rfl


@[simp] theorem finiteProduct_session_card (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) :
    Fintype.card (finiteProduct D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB).I =
      B.nLeft * Fintype.card D₁.I := by
  change Fintype.card (Fin B.nLeft × D₁.I) = _
  simp

@[simp] theorem finiteProduct_cut_card (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) :
    (finiteProduct D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB).cut.card =
      B.nLeft * D₁.cut.card + B.nRight * D₂.cut.card := by
  classical
  change (physicalCut (F := {e : D₁.E // e ∈ D₁.cut}) B
    (D₂.cut : Set D₂.E) (a₂ - 1)).card = _
  rw [physicalCut_card]
  simp [Nat.card_eq_fintype_card]

@[simp] theorem finiteProduct_edge_card (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) :
    Fintype.card (finiteProduct D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB).E =
      a₂ * B.nLeft * D₁.cut.card + B.nRight * Fintype.card D₂.E := by
  classical
  change Fintype.card (PhysicalProductEdge B {e : D₁.E // e ∈ D₁.cut} D₂.E (a₂ - 1)) = _
  rw [physicalProduct_edge_card]
  simp [Nat.sub_add_cancel ha₂]

private theorem counts_ext {c d : Counts} (hk : c.k = d.k) (hf : c.f = d.f) (hm : c.m = d.m) : c = d := by
  cases c
  cases d
  simp_all

theorem finiteProduct_counts (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) :
    (finiteProduct D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB).counts =
      D₁.counts.product D₂.counts a₂ B.nLeft B.nRight ha₂ B.left_nonempty := by
  apply counts_ext
  · exact finiteProduct_session_card D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB
  · exact finiteProduct_cut_card D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB
  · exact finiteProduct_edge_card D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB

theorem baseInput_counts (q : ℕ) : (baseInput q).counts = Counts.base q := by
  apply counts_ext
  · change Fintype.card (Fin q) = q
    simp
  · change ({Sum.inr (Sum.inl ())} : Finset (BaseEdge q)).card = 1
    simp
  · exact base_edge_card q


/-- The geometric theorem is applied to the exact graph, terminals and cut
of the packaged finite product, including normalization of the inner factor. -/
theorem finiteProduct_distance (D₁ D₂ : FiniteInput) (a₁ a₂ : ℕ)
    (ht₁ : D₁.time ≤ a₁) (ht₂ : D₂.time ≤ a₂) (ha₂ : 1 ≤ a₂)
    (B : ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I))
    (hB : B.graph.Connected) (b₁ b₂ : ℕ)
    (hD₁ : D₁.graph.OwnPairDistanceAtLeast (D₁.cut : Set D₁.E)
      (fun i => D₁.terminal (i,false)) (fun i => D₁.terminal (i,true)) b₁)
    (hD₂ : D₂.graph.OwnPairDistanceAtLeast (D₂.cut : Set D₂.E)
      (fun i => D₂.terminal (i,false)) (fun i => D₂.terminal (i,true)) b₂)
    (hgirth : B.GirthAtLeast (2 * (b₁ * b₂))) :
    let D := finiteProduct D₁ D₂ a₁ a₂ ht₁ ht₂ ha₂ B hB
    D.graph.OwnPairDistanceAtLeast (D.cut : Set D.E)
      (fun i => D.terminal (i,false)) (fun i => D.terminal (i,true)) (b₁ * b₂) := by
  classical
  exact LiLi.InputFamilyTreeBridge.physicalProduct_distance B D₁.graph (D₁.cut : Set D₁.E)
    (actualArcIndex D₁) (fun f : {e : D₁.E // e ∈ D₁.cut} => D₁.graph.endpoint f.val)
    (fun f => D₁.graph.loopless f.val) (LiLi.InputNormalization.normalizedGraph D₂)
    (D₂.cut : Set D₂.E) (a₂ - 1) b₁ b₂
    (fun i => D₁.terminal (i,false)) (fun i => D₁.terminal (i,true))
    hD₁ (LiLi.InputNormalization.normalized_distance D₂ b₂ hD₂) hgirth

/-- A genuine recursive family of finite connected graph/code witnesses and
exact integer count ratios. Its omitted distance invariant is a deliberately
separate geometric obligation, so this is not `FullFamilyExistence`. -/
theorem coded_family_exists (hex : HighGirthExistence) :
    ∀ h : ℕ, ∀ r : ℚ, 5 ≤ r → ∃ D : FiniteInput,
      D.time = codeTime h ∧ r ≤ D.counts.R ∧ 3 ≤ D.counts.U := by
  intro h
  induction h with
  | zero =>
      intro r hr
      refine ⟨baseInput (ceilingTarget r), rfl, ?_⟩
      rw [baseInput_counts]
      exact base_counts_ratio hr
  | succ h ih =>
      intro r hr
      obtain ⟨D₁, ht₁, hR₁, hU₁⟩ := ih (3 * r) (by linarith)
      obtain ⟨D₂, ht₂, hR₂, hU₂⟩ := ih (max 5 D₁.counts.U) (le_max_left _ _)
      have hR₂five : 5 ≤ D₂.counts.R := (le_max_left _ _).trans hR₂
      obtain ⟨hd,hk⟩ := cover_degree_admissible D₁.counts D₂.counts hU₁ hR₂five
      have hb := deletedDistance_lower h
      obtain ⟨B,hconn,_hgirth⟩ := hex (2 * (D₁.counts.m - D₁.counts.f)) D₂.counts.k
        (deletedDistance h * deletedDistance h) hd hk (by nlinarith)
      change ColoredCover (2 * (Fintype.card D₁.E - D₁.cut.card)) (Fintype.card D₂.I) at B
      have ha := codeTime_lower h
      have ha' : 1 ≤ codeTime h := by omega
      let D := finiteProduct D₁ D₂ (codeTime h) (codeTime h)
        (le_of_eq ht₁) (le_of_eq ht₂) ha' B hconn
      refine ⟨D, ?_, ?_, ?_⟩
      · exact (codeTime_succ h).symm
      · change r ≤ (finiteProduct D₁ D₂ _ _ _ _ _ _ _).counts.R
        rw [finiteProduct_counts]
        exact product_counts_target D₁.counts D₂.counts (codeTime h) B.nLeft B.nRight
          ha' B.left_nonempty B.right_nonempty (by omega) B.degree_identity (by linarith) hR₁ hR₂
      · change 3 ≤ (finiteProduct D₁ D₂ _ _ _ _ _ _ _).counts.U
        rw [finiteProduct_counts]
        exact product_counts_U_lower D₁.counts D₂.counts (codeTime h) B.nLeft B.nRight
          ha B.left_nonempty B.right_nonempty (by omega) B.degree_identity hU₂

/-- Unconditional finite graph/code witnesses with exact ratios; the separate
arbitrary-path distance invariant is still required for FullFamilyExistence. -/
theorem coded_family_exists_unconditional :
    ∀ h : ℕ, ∀ r : ℚ, 5 ≤ r → ∃ D : FiniteInput,
      D.time = codeTime h ∧ r ≤ D.counts.R ∧ 3 ≤ D.counts.U :=
  coded_family_exists LiLi.HighGirth.highGirthExistence


/-- Exact conversion from the level-three rational parameter statement to the
integer inequalities consumed by the metric certificate. -/
theorem h3_parameter_extraction (D : FiniteInput)
    (hp : D.HasParameters 3 390625) :
    D.time ≤ 6561 ∧
    D.graph.OwnPairDistanceAtLeast (D.cut : Set D.E)
      (fun i => D.terminal (i,false)) (fun i => D.terminal (i,true)) 390625 ∧
    390625 * D.cut.card ≤ Fintype.card D.I := by
  have ht : D.time ≤ 6561 := by simpa [codeTime] using hp.1
  have hd := hp.2.1
  norm_num [deletedDistance] at hd
  have hf : (0 : ℚ) < D.cut.card := by
    exact_mod_cast Finset.card_pos.mpr D.cut_nonempty
  have hr : (390625 : ℚ) * D.cut.card ≤ Fintype.card D.I :=
    (le_div_iff₀ hf).mp hp.2.2
  exact ⟨ht,hd,by exact_mod_cast hr⟩

noncomputable def h3SharedCode (D : FiniteInput)
    (hp : D.HasParameters 3 390625) :
    CausalBinaryCode D.graph (fun i => D.terminal (i,false))
      (fun i => D.terminal (i,true)) 13122 :=
  D.code.serialize.padTime 13122 (by have := (h3_parameter_extraction D hp).1; omega)

theorem h3SharedCode_shared (D : FiniteInput) (hp : D.HasParameters 3 390625) :
    (h3SharedCode D hp).SharedCapacity :=
  D.code.serialize.padTime_shared 13122 _ D.code.serialize_shared

theorem h3_budgets (D : FiniteInput) (hp : D.HasParameters 3 390625)
    {layers cutGates : ℕ}
    (hl : layers ≤ 12 * 13122) (hg : cutGates ≤ 12 * 13122 * D.cut.card) :
    2 * layers < 390625 ∧ 2 * cutGates < Fintype.card D.I := by
  have hc := Finset.card_pos.mpr D.cut_nonempty
  have hk := (h3_parameter_extraction D hp).2.2
  have hh := h3_metric_conditions hc
    (L := layers) (g := cutGates) (k := Fintype.card D.I)
    (by simpa [codeTime] using hl) (by simpa [codeTime] using hg)
    (by simpa [deletedDistance] using hk)
  simpa [deletedDistance] using hh


/-- The full finite family, with real graphs, causal binary codes, nonempty
cuts, disjoint terminals, and the actual arbitrary-walk distance invariant.
All high-girth, composition, normalization and path obligations used here are
proved in the imported Lean modules. -/
theorem full_family_with_aux :
    ∀ h : ℕ, ∀ r : ℚ, 5 ≤ r → ∃ D : FiniteInput,
      D.time = codeTime h ∧ D.HasParameters h r ∧ 3 ≤ D.counts.U := by
  intro h
  induction h with
  | zero =>
      intro r hr
      refine ⟨baseInput (ceilingTarget r), rfl, baseInput_hasParameters r, ?_⟩
      rw [baseInput_counts]
      exact (base_counts_ratio hr).2
  | succ h ih =>
      intro r hr
      obtain ⟨D₁,ht₁,hp₁,hU₁⟩ := ih (3 * r) (by linarith)
      obtain ⟨D₂,ht₂,hp₂,hU₂⟩ := ih (max 5 D₁.counts.U) (le_max_left _ _)
      have hR₁ : 3 * r ≤ D₁.counts.R := hp₁.2.2
      have hR₂ : max 5 D₁.counts.U ≤ D₂.counts.R := hp₂.2.2
      have hR₂five : 5 ≤ D₂.counts.R := (le_max_left _ _).trans hR₂
      obtain ⟨hd,hk⟩ := cover_degree_admissible D₁.counts D₂.counts hU₁ hR₂five
      have hb := deletedDistance_lower h
      obtain ⟨B,hconn,hgirth⟩ := LiLi.HighGirth.highGirthExistence
        (2 * (D₁.counts.m - D₁.counts.f)) D₂.counts.k
        (deletedDistance h * deletedDistance h) hd hk (by nlinarith)
      have ha := codeTime_lower h
      have ha' : 1 ≤ codeTime h := by omega
      let D := finiteProduct D₁ D₂ (codeTime h) (codeTime h)
        (le_of_eq ht₁) (le_of_eq ht₂) ha' B hconn
      have ht : D.time = codeTime (h + 1) := (codeTime_succ h).symm
      refine ⟨D,ht,⟨ht.le,?_,?_⟩,?_⟩
      · rw [deletedDistance_succ]
        exact finiteProduct_distance D₁ D₂ (codeTime h) (codeTime h)
          (le_of_eq ht₁) (le_of_eq ht₂) ha' B hconn
          (deletedDistance h) (deletedDistance h) hp₁.2.1 hp₂.2.1 hgirth
      · change r ≤ (finiteProduct D₁ D₂ _ _ _ _ _ _ _).counts.R
        rw [finiteProduct_counts]
        exact product_counts_target D₁.counts D₂.counts (codeTime h) B.nLeft B.nRight
          ha' B.left_nonempty B.right_nonempty (by omega) B.degree_identity (by linarith) hR₁ hR₂
      · change 3 ≤ (finiteProduct D₁ D₂ _ _ _ _ _ _ _).counts.U
        rw [finiteProduct_counts]
        exact product_counts_U_lower D₁.counts D₂.counts (codeTime h) B.nLeft B.nRight
          ha B.left_nonempty B.right_nonempty (by omega) B.degree_identity hU₂

theorem fullFamilyExistence : FullFamilyExistence := by
  intro h r hr
  obtain ⟨D,_,hp,_⟩ := full_family_with_aux h r hr
  exact ⟨D,hp⟩

/-- Exact level-three source for the circuit/wire/metric reduction. -/
theorem exists_h3_shared_input :
    ∃ D : FiniteInput, ∃ C : CausalBinaryCode D.graph
      (fun i => D.terminal (i,false)) (fun i => D.terminal (i,true)) 13122,
      C.SharedCapacity ∧
      D.graph.OwnPairDistanceAtLeast (D.cut : Set D.E)
        (fun i => D.terminal (i,false)) (fun i => D.terminal (i,true)) 390625 ∧
      390625 * D.cut.card ≤ Fintype.card D.I := by
  obtain ⟨D,_,hp,_⟩ := full_family_with_aux 3 390625 (by norm_num)
  exact ⟨D,h3SharedCode D hp,h3SharedCode_shared D hp,(h3_parameter_extraction D hp).2⟩

#print axioms finiteProduct
#print axioms coded_family_exists
#print axioms coded_family_exists_unconditional
#print axioms h3SharedCode_shared
#print axioms h3_budgets
#print axioms finiteProduct_distance
#print axioms fullFamilyExistence
#print axioms exists_h3_shared_input

end LiLi.InputFamily
