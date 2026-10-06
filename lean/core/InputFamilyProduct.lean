import InputFamily

/-!
# Product-code composition work

This module imports the stable finite graph/code interface. Each compiled
construction below supplies real causal-code data. The final repeated HWZ
outer simulation and deleted-distance extraction are still separate goals.
-/

namespace LiLi.InputFamily

/-- Restrict the ultimate independent input tuple to one copy. -/
def copyProjection {L I : Type*} (l : L) :
    ((L × I) → Bit) →ₗ[Bit] (I → Bit) :=
  LinearMap.pi (fun i => LinearMap.proj (l, i))

namespace CausalBinaryCode

/-- Run finitely many copies of a code simultaneously on edge-disjoint physical
images. Vertex images need not be disjoint or injective: shared local hosts do
not create shared physical channels. -/
noncomputable def parallelOn {V E I L W D : Type*} [Fintype I] [Fintype L]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (H : EdgeGraph W D)
    (host : L → V → W) (edgeMap : L → E → D)
    (endpoint_eq : ∀ l e b, H.endpoint (edgeMap l e) b = host l (G.endpoint e b))
    (edge_injective : Function.Injective (fun le : L × E => edgeMap le.1 le.2)) :
    CausalBinaryCode H (fun li : L × I => host li.1 (source li.2))
      (fun li : L × I => host li.1 (sink li.2)) T := by
  classical
  let n := Fintype.card (L × Fin C.eventCount)
  let ε : Fin n ≃ (L × Fin C.eventCount) := (Fintype.equivFin _).symm
  let tm : Fin n → Fin T := fun e => C.time (ε e).2
  let ed : Fin n → D := fun e => edgeMap (ε e).1 (C.edge (ε e).2)
  let dr : Fin n → Bool := fun e => C.direction (ε e).2
  let src : L × I → W := fun li => host li.1 (source li.2)
  let snk : L × I → W := fun li => host li.1 (sink li.2)
  let py : Fin n → LinearForm (L × I) :=
    fun e => (C.payload (ε e).2).comp (copyProjection (ε e).1)
  let rcv : Fin n → W := fun e => H.endpoint (ed e) (!(dr e))
  have run (l : L) := C.placed_subroutine_correct src rcv (fun e => (tm e).val) py
    (host l) 0 (fun e => ε.symm (l,e)) (copyProjection l)
    (by intro e; simp [tm])
    (by intro e; simp [rcv, ed, dr, endpoint_eq])
    (by intro e; simp [py])
    (by
      intro i
      change LinearMap.proj (l,i) ∈ localKnowledge src rcv (fun e => (tm e).val) py (src (l,i)) 0
      exact localKnowledge_source src rcv (fun e => (tm e).val) py (l,i) 0)
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    have hed : ed e = ed p := congrArg (fun z => z.2.1) h
    have hle : ((ε e).1, C.edge (ε e).2) = ((ε p).1, C.edge (ε p).2) :=
      edge_injective hed
    have hl : (ε e).1 = (ε p).1 := congrArg (fun z : L × E => z.1) hle
    have he : C.edge (ε e).2 = C.edge (ε p).2 := congrArg (fun z : L × E => z.2) hle
    have ht : C.time (ε e).2 = C.time (ε p).2 := congrArg Prod.fst h
    have hd : C.direction (ε e).2 = C.direction (ε p).2 := congrArg (fun z => z.2.2) h
    have hp : (ε e).2 = (ε p).2 := C.fullDuplexBudget (by simp [ht,he,hd])
    apply ε.injective
    exact Prod.ext hl hp
  refine CausalBinaryCode.ofLocalKnowledge H src snk T n tm ed dr py budget ?_ ?_
  · intro e
    have hh := (run (ε e).1).1 (ε e).2
    simpa [tm,ed,dr,py,rcv,endpoint_eq] using hh
  · rintro ⟨l,i⟩
    have hh := (run l).2 i
    simpa [rcv,snk,copyProjection] using hh



/-- Relabel sessions by an equivalence, preserving the exact physical schedule. -/
noncomputable def reindexSessions {V E I J : Type*} [Fintype I] [Fintype J]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (σ : J ≃ I) :
    CausalBinaryCode G (source ∘ σ) (sink ∘ σ) T := by
  let P : (J → Bit) →ₗ[Bit] (I → Bit) := LinearMap.pi (fun i => LinearMap.proj (σ.symm i))
  refine {
    eventCount := C.eventCount
    time := C.time, edge := C.edge, direction := C.direction
    sourceCoeff := fun e j => C.sourceCoeff e (σ j)
    predecessorCoeff := C.predecessorCoeff
    payload := fun e => (C.payload e).comp P
    source_local := fun e j h => C.source_local e (σ j) h
    predecessor_local := C.predecessor_local
    payload_equation := ?_
    decoderSourceCoeff := fun i j => C.decoderSourceCoeff (σ i) (σ j)
    decoderEventCoeff := fun i e => C.decoderEventCoeff (σ i) e
    decoder_source_local := fun i j h => C.decoder_source_local (σ i) (σ j) h
    decoder_event_local := fun i e h => C.decoder_event_local (σ i) e h
    exact_decoder := ?_
    fullDuplexBudget := C.fullDuplexBudget }
  · intro e x
    have h := C.payload_equation e (P x)
    rw [← σ.sum_comp (fun i => C.sourceCoeff e i * (P x) i)] at h
    simpa [P] using h
  · intro i x
    have h := C.exact_decoder (σ i) (P x)
    rw [← σ.sum_comp (fun j => C.decoderSourceCoeff (σ i) j * (P x) j)] at h
    simpa [P] using h

/-! ## Serial simulation through an actual channel-transport code -/

noncomputable def roundPacket {V E I : Type*} [Fintype I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (t : Fin T) (ed : E × Bool) :
    LinearForm I := by
  classical
  exact ∑ e, if (C.time e, C.edge e, C.direction e) = (t, ed.1, ed.2)
    then C.payload e else 0

theorem roundPacket_event {V E I : Type*} [Fintype I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (e : Fin C.eventCount) :
    C.roundPacket (C.time e) (C.edge e, C.direction e) = C.payload e := by
  classical
  unfold roundPacket
  rw [Finset.sum_eq_single e]
  · simp
  · intro p _ hne
    have hp : (C.time p, C.edge p, C.direction p) ≠
        (C.time e, C.edge e, C.direction e) := by
      intro h
      exact hne (C.fullDuplexBudget h)
    simp [hp]
  · simp

theorem roundPacket_known {V E I : Type*} [Fintype I]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) (t : Fin T)
    (K : V → Submodule Bit (LinearForm I))
    (hk : ∀ e, C.time e = t → C.payload e ∈ K (G.endpoint (C.edge e) (C.direction e)))
    (ed : E × Bool) : C.roundPacket t ed ∈ K (G.endpoint ed.1 ed.2) := by
  classical
  apply Submodule.sum_mem
  intro e _
  split_ifs with h
  · have ht : C.time e = t := congrArg Prod.fst h
    have he : C.edge e = ed.1 := congrArg (fun z => z.2.1) h
    have hd : C.direction e = ed.2 := congrArg (fun z => z.2.2) h
    simpa [he,hd] using hk e ht
  · exact Submodule.zero_mem _

/-- Repeatedly run an actual exact transport code for every directed outer
channel. This constructs the complete simulated causal code, including the
pre-phase history induction, all-input correctness, and physical edge budget.
The transport code is an explicit `CausalBinaryCode`, not an assumed transfer
function or an uncharged communication primitive. -/
noncomputable def composeThrough {V E I W D : Type*} [Fintype I] [Fintype E]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (outer : CausalBinaryCode G source sink T) (H : EdgeGraph W D)
    (host : V → W) (S : ℕ)
    (transport : CausalBinaryCode H
      (fun ed : E × Bool => host (G.endpoint ed.1 ed.2))
      (fun ed : E × Bool => host (G.endpoint ed.1 (!ed.2))) S) :
    CausalBinaryCode H (host ∘ source) (host ∘ sink) (T * S) := by
  classical
  let n := Fintype.card (Fin T × Fin transport.eventCount)
  let ε : Fin n ≃ (Fin T × Fin transport.eventCount) := (Fintype.equivFin _).symm
  let tm : Fin n → Fin (T * S) :=
    fun e => finProdFinEquiv ((ε e).1, transport.time (ε e).2)
  let ed : Fin n → D := fun e => transport.edge (ε e).2
  let dr : Fin n → Bool := fun e => transport.direction (ε e).2
  let P : Fin T → (I → Bit) →ₗ[Bit] ((E × Bool) → Bit) :=
    fun t => LinearMap.pi (outer.roundPacket t)
  let py : Fin n → LinearForm I :=
    fun e => (transport.payload (ε e).2).comp (P (ε e).1)
  let rcv : Fin n → W := fun e => H.endpoint (ed e) (!(dr e))
  let K : W → ℕ → Submodule Bit (LinearForm I) :=
    localKnowledge (host ∘ source) rcv (fun e => (tm e).val) py
  have run (t : Fin T) (hk : ∀ c, outer.roundPacket t c ∈
      K (host (G.endpoint c.1 c.2)) (t.val * S)) :=
    transport.placed_subroutine_correct (host ∘ source) rcv (fun e => (tm e).val) py
      id (t.val * S) (fun e => ε.symm (t,e)) (P t)
      (by intro e; simp [tm, finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
      (by intro e; simp [rcv,ed,dr])
      (by intro e; simp [py])
      (by intro c; exact hk c)
  have packetKnown (t : Fin T)
      (hist : ∀ e, (outer.time e).val < t.val → outer.payload e ∈
        K (host (G.endpoint (outer.edge e) (!(outer.direction e)))) (t.val * S)) :
      ∀ c, outer.roundPacket t c ∈ K (host (G.endpoint c.1 c.2)) (t.val * S) := by
    apply outer.roundPacket_known t (fun v => K (host v) (t.val * S))
    intro e he
    have hh := outer.substituted_payload_mem (LinearMap.id : (I → Bit) →ₗ[Bit] (I → Bit))
      (K (host (G.endpoint (outer.edge e) (outer.direction e))) (t.val * S)) e
    apply hh
    · intro i hi
      have hs := localKnowledge_source (host ∘ source) rcv (fun e => (tm e).val) py i (t.val * S)
      simpa [K, Function.comp_def, outer.source_local e i hi] using hs
    · intro p hp
      obtain ⟨hloc, htime⟩ := outer.predecessor_local e p hp
      rw [he] at htime
      simpa [hloc] using hist p htime
  have history : ∀ t : ℕ, t ≤ T → ∀ e, (outer.time e).val < t →
      outer.payload e ∈ K (host (G.endpoint (outer.edge e) (!(outer.direction e)))) (t * S) := by
    intro t
    induction t with
    | zero => intro _ e he; omega
    | succ t ih =>
        intro ht e he
        have ht' : t < T := by omega
        let tf : Fin T := ⟨t,ht'⟩
        have hist := ih (by omega)
        by_cases hearly : (outer.time e).val < t
        · exact localKnowledge_mono _ _ _ _ _ (Nat.mul_le_mul_right S (by omega)) (hist e hearly)
        · have heq : outer.time e = tf := by apply Fin.ext; simp [tf]; omega
          have hh := (run tf (packetKnown tf hist)).2 (outer.edge e, outer.direction e)
          change outer.roundPacket tf (outer.edge e, outer.direction e) ∈
            K (host (G.endpoint (outer.edge e) (!(outer.direction e)))) (t * S + S) at hh
          rw [← heq, outer.roundPacket_event] at hh
          simpa [Nat.succ_mul] using hh
  have budget : Function.Injective (fun e => (tm e, ed e, dr e)) := by
    intro e p h
    have ht := finProdFinEquiv.injective (congrArg Prod.fst h)
    have ht₁ : (ε e).1 = (ε p).1 := congrArg (fun z : Fin T × Fin S => z.1) ht
    have ht₂ : transport.time (ε e).2 = transport.time (ε p).2 := congrArg (fun z : Fin T × Fin S => z.2) ht
    have he : transport.edge (ε e).2 = transport.edge (ε p).2 := congrArg (fun z => z.2.1) h
    have hd : transport.direction (ε e).2 = transport.direction (ε p).2 := congrArg (fun z => z.2.2) h
    have hp := transport.fullDuplexBudget (show
      (transport.time (ε e).2, transport.edge (ε e).2, transport.direction (ε e).2) =
      (transport.time (ε p).2, transport.edge (ε p).2, transport.direction (ε p).2) by simp [ht₂,he,hd])
    exact ε.injective (Prod.ext ht₁ hp)
  refine CausalBinaryCode.ofLocalKnowledge H (host ∘ source) (host ∘ sink)
    (T * S) n tm ed dr py budget ?_ ?_
  · intro e
    have hh := (run (ε e).1 (packetKnown (ε e).1
      (history (ε e).1.val (Nat.le_of_lt (ε e).1.isLt)))).1 (ε e).2
    simpa [tm,ed,dr,py,rcv,K,finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hh
  · intro i
    have hh := outer.substituted_decoder_mem (LinearMap.id : (I → Bit) →ₗ[Bit] (I → Bit))
      (K (host (sink i)) (T * S)) i
    apply hh
    · intro j hj
      have hs := localKnowledge_source (host ∘ source) rcv (fun e => (tm e).val) py j (T * S)
      simpa [K, Function.comp_def, outer.decoder_source_local i j hj] using hs
    · intro e he
      simpa [outer.decoder_event_local i e he] using history T le_rfl e (outer.time e).isLt

end CausalBinaryCode

/-- The entire collection of inner copies in the actual physical product
admits a concrete simultaneous code, with its assigned interface vertices and
its original inner duration. Every inner demand remains a scalar binary tuple
coordinate; no field enlargement or independence hypothesis is imported. -/
noncomputable def physicalInnerParallelCode {d k : ℕ} (B : ColoredCover d k)
    {V W F E : Type*}
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V)
    (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (A : ℕ)
    (C : CausalBinaryCode inner (fun i => Sum.inl (i,false))
      (fun i => Sum.inl (i,true)) (A + 1)) :
    CausalBinaryCode (physicalProduct B arc harc cutEndpoint hcut inner A)
      (fun ri : Fin B.nRight × Fin k =>
        Sum.inl (innerEmbedding B arc ri.1 (Sum.inl (ri.2,false))))
      (fun ri : Fin B.nRight × Fin k =>
        Sum.inl (innerEmbedding B arc ri.1 (Sum.inl (ri.2,true)))) (A + 1) := by
  apply C.parallelOn (physicalProduct B arc harc cutEndpoint hcut inner A)
    (fun r v => Sum.inl (innerEmbedding B arc r v)) (fun r e => Sum.inr (r,e))
  · intro r e b
    rfl
  · intro re re' h
    exact Sum.inr.inj h


/-- Edge-disjoint copies of a graph. -/
def copiedGraph {V E : Type*} (L : Type*) (G : EdgeGraph V E) : EdgeGraph (L × V) (L × E) where
  endpoint le b := (le.1, G.endpoint le.2 b)
  loopless := by
    intro le h
    exact G.loopless le.2 (congrArg (fun z : L × V => z.2) h)

noncomputable def copiedCode {V E I L : Type*} [Fintype I] [Fintype L]
    {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
    (C : CausalBinaryCode G source sink T) :
    CausalBinaryCode (copiedGraph L G)
      (fun li : L × I => (li.1, source li.2))
      (fun li : L × I => (li.1, sink li.2)) T :=
  C.parallelOn (copiedGraph L G) (fun l v => (l,v)) (fun l e => (l,e))
    (fun _ _ _ => rfl) (fun _ _ h => h)

abbrev NoncutArc {E : Type*} (F : Set E) := {e : E // e ∉ F} × Bool


theorem arc_degree_count {E : Type*} [Fintype E] (F : Set E) {d : ℕ}
    (arcIndex : Fin d ≃ NoncutArc F) :
    d = 2 * (Fintype.card E - Nat.card {e : E // e ∈ F}) := by
  classical
  have h := Fintype.card_congr arcIndex
  simp only [NoncutArc, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at h
  have hc : Fintype.card {e : E // e ∉ F} =
      Fintype.card E - Fintype.card {e : E // e ∈ F} :=
    Fintype.card_subtype_compl (fun e : E => e ∈ F)
  rw [hc] at h
  simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using h

/-- Each undirected noncut edge supplies both directed arc interfaces. -/
def directedArc {V E : Type*} (G : EdgeGraph V E) (F : Set E) {d : ℕ}
    (arcIndex : Fin d ≃ NoncutArc F) (c : Fin d) (b : Bool) : V :=
  G.endpoint (arcIndex c).1.val (Bool.xor (arcIndex c).2 b)

theorem directedArc_loopless {V E : Type*} (G : EdgeGraph V E) (F : Set E) {d : ℕ}
    (arcIndex : Fin d ≃ NoncutArc F) (c : Fin d) :
    directedArc G F arcIndex c false ≠ directedArc G F arcIndex c true := by
  cases h : (arcIndex c).2
  · simpa [directedArc,h] using G.loopless (arcIndex c).1.val
  · simpa [directedArc,h] using (G.loopless (arcIndex c).1.val).symm

/-- The phase sessions are exactly all directed channels in all outer copies.
No channel is dropped or duplicated: cut sessions and noncut sessions occupy
the two sides of the sum. -/
noncomputable def phaseSessionEquiv {E : Type*} (F : Set E) {d k : ℕ}
    (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F) :
    ((Fin B.nRight × Fin k) ⊕ ((Fin B.nLeft × {e : E // e ∈ F}) × Bool)) ≃
      ((Fin B.nLeft × E) × Bool) := by
  classical
  refine {
    toFun := fun s => match s with
      | Sum.inl rj =>
          let lc := B.edgeEquiv.symm rj
          let ed := arcIndex lc.2
          ((lc.1,ed.1.val),ed.2)
      | Sum.inr ((l,e),b) => ((l,e.val),b)
    invFun := fun ((l,e),b) =>
      if he : e ∈ F then Sum.inr ((l,⟨e,he⟩),b)
      else Sum.inl (B.edgeEquiv (l,arcIndex.symm (⟨e,he⟩,b)))
    left_inv := ?_
    right_inv := ?_ }
  · rintro (rj | ⟨⟨l,e⟩,b⟩)
    · have hn := (arcIndex (B.edgeEquiv.symm rj).2).1.property
      simp [hn]
    · simp [e.property]
  · rintro ⟨⟨l,e⟩,b⟩
    by_cases he : e ∈ F <;> simp [he]


def phaseSource {d k : ℕ} (B : ColoredCover d k) {V W F : Type*}
    (arc : Fin d → Bool → V) (cutEndpoint : F → Bool → V) (A : ℕ) :
    ((Fin B.nRight × Fin k) ⊕ ((Fin B.nLeft × F) × Bool)) →
      PhysicalProductVertex B V W F A
  | Sum.inl (r,j) => Sum.inl (innerEmbedding B arc r (Sum.inl (j,false)))
  | Sum.inr ((l,f),b) => Sum.inl (Sum.inl (l,cutEndpoint f b))

def phaseSink {d k : ℕ} (B : ColoredCover d k) {V W F : Type*}
    (arc : Fin d → Bool → V) (cutEndpoint : F → Bool → V) (A : ℕ) :
    ((Fin B.nRight × Fin k) ⊕ ((Fin B.nLeft × F) × Bool)) →
      PhysicalProductVertex B V W F A
  | Sum.inl (r,j) => Sum.inl (innerEmbedding B arc r (Sum.inl (j,true)))
  | Sum.inr ((l,f),b) => Sum.inl (Sum.inl (l,cutEndpoint f (!b)))

def outerHost {d k : ℕ} (B : ColoredCover d k) {V W F : Type*} (A : ℕ)
    (lv : Fin B.nLeft × V) : PhysicalProductVertex B V W F A := Sum.inl (Sum.inl lv)

theorem phaseSource_alignment {V E W : Type*} (G : EdgeGraph V E) (F : Set E)
    {d k : ℕ} (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F) (A : ℕ)
    (s : (Fin B.nRight × Fin k) ⊕ ((Fin B.nLeft × {e : E // e ∈ F}) × Bool)) :
    phaseSource (W := W) B (directedArc G F arcIndex) (fun f b => G.endpoint f.val b) A s =
      outerHost B A ((copiedGraph (Fin B.nLeft) G).endpoint
        (phaseSessionEquiv F B arcIndex s).1 (phaseSessionEquiv F B arcIndex s).2) := by
  rcases s with ⟨r,j⟩ | ⟨⟨l,f⟩,b⟩
  · have hc : B.rightType r = (B.edgeEquiv.symm (r,j)).2 := by
      have h := B.first_color (B.edgeEquiv.symm (r,j)).1 (B.edgeEquiv.symm (r,j)).2
      simpa using h
    simp [phaseSource, innerEmbedding, directedArc, phaseSessionEquiv, outerHost,
      copiedGraph, hc]
  · rfl

theorem phaseSink_alignment {V E W : Type*} (G : EdgeGraph V E) (F : Set E)
    {d k : ℕ} (B : ColoredCover d k) (arcIndex : Fin d ≃ NoncutArc F) (A : ℕ)
    (s : (Fin B.nRight × Fin k) ⊕ ((Fin B.nLeft × {e : E // e ∈ F}) × Bool)) :
    phaseSink (W := W) B (directedArc G F arcIndex) (fun f b => G.endpoint f.val b) A s =
      outerHost B A ((copiedGraph (Fin B.nLeft) G).endpoint
        (phaseSessionEquiv F B arcIndex s).1 (!(phaseSessionEquiv F B arcIndex s).2)) := by
  rcases s with ⟨r,j⟩ | ⟨⟨l,f⟩,b⟩
  · have hc : B.rightType r = (B.edgeEquiv.symm (r,j)).2 := by
      have h := B.first_color (B.edgeEquiv.symm (r,j)).1 (B.edgeEquiv.symm (r,j)).2
      simpa using h
    simp [phaseSink, innerEmbedding, directedArc, phaseSessionEquiv, outerHost,
      copiedGraph, hc]
  · rfl

#print axioms CausalBinaryCode.composeThrough
#print axioms CausalBinaryCode.parallelOn
#print axioms physicalInnerParallelCode

end LiLi.InputFamily
