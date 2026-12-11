import InputFamily

namespace V2.MergeCode
open LiLi.InputFamily
open scoped BigOperators

variable {V E : Type*} {n m T : Nat} {G : EdgeGraph V E}
  {sA tA : Fin n → V} {sB tB : Fin m → V}
  (A : CausalBinaryCode G sA tA T) (B : CausalBinaryCode G sB tB T)

abbrev split {k l : Nat} : Fin (k+l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm

def fromSites {k l : Nat} (a : Fin k → V) (b : Fin l → V) (i : Fin (k+l)) : V :=
  (split i).elim a b

abbrev Event := Fin (A.eventCount + B.eventCount)
def edge (e : Event A B) : E := (split e).elim A.edge B.edge
def time (e : Event A B) : Fin T := (split e).elim A.time B.time
def dir (e : Event A B) : Bool := (split e).elim A.direction B.direction

private noncomputable def inLeft (n m : Nat) :
    (Fin (n+m) → Bit) →ₗ[Bit] (Fin n → Bit) :=
  LinearMap.pi fun i => LinearMap.proj (finSumFinEquiv (.inl i))
private noncomputable def inRight (n m : Nat) :
    (Fin (n+m) → Bit) →ₗ[Bit] (Fin m → Bit) :=
  LinearMap.pi fun i => LinearMap.proj (finSumFinEquiv (.inr i))

@[simp] private theorem inLeft_apply (x : Fin (n+m) → Bit) (i : Fin n) :
    inLeft n m x i = x (finSumFinEquiv (.inl i)) := by simp [inLeft]
@[simp] private theorem inRight_apply (x : Fin (n+m) → Bit) (i : Fin m) :
    inRight n m x i = x (finSumFinEquiv (.inr i)) := by simp [inRight]

private theorem sum_split {k l : Nat} (f : Fin k ⊕ Fin l → Bit) :
    (∑ i : Fin (k+l), f (split i)) = (∑ i : Fin k, f (.inl i)) + (∑ i : Fin l, f (.inr i)) := by
  exact (Fintype.sum_equiv split _ _ (by intro x; rfl)).trans (Fintype.sum_sum_type f)

private theorem sum_split' {k l : Nat} (f : Fin (k+l) → Bit) :
    (∑ i, f i) = (∑ i : Fin k, f (finSumFinEquiv (.inl i))) +
      (∑ i : Fin l, f (finSumFinEquiv (.inr i))) := by
  simpa using sum_split (fun i => f (finSumFinEquiv i))

private def block {J K L M : Type*} (a : J → L → Bit) (b : K → M → Bit) :
    (J ⊕ K) → (L ⊕ M) → Bit
  | .inl e, .inl i => a e i
  | .inr e, .inr i => b e i
  | _, _ => 0

private def sources (e : Event A B) (i : Fin (n+m)) : Bit :=
  block A.sourceCoeff B.sourceCoeff (split e) (split i)

private def predecessors (e p : Event A B) : Bit :=
  block A.predecessorCoeff B.predecessorCoeff (split e) (split p)

private def decSrc (i j : Fin (n+m)) : Bit :=
  block A.decoderSourceCoeff B.decoderSourceCoeff (split i) (split j)

private def decEv (i : Fin (n+m)) (e : Event A B) : Bit :=
  block A.decoderEventCoeff B.decoderEventCoeff (split i) (split e)

private noncomputable def payload (e : Event A B) : LinearForm (Fin (n+m)) :=
  match split e with
  | .inl j => (A.payload j).comp (inLeft n m)
  | .inr j => (B.payload j).comp (inRight n m)

private theorem sources_local (e : Event A B) (i : Fin (n+m))
    (h : sources A B e i ≠ 0) :
    fromSites sA sB i = G.endpoint (edge A B e) (dir A B e) := by
  cases he : split e <;> cases hi : split i <;>
    simp [sources, block, fromSites, edge, dir, he, hi] at h ⊢
  · exact A.source_local _ _ h
  · exact B.source_local _ _ h

private theorem prior_local (e p : Event A B) (h : predecessors A B e p ≠ 0) :
    G.endpoint (edge A B p) (!(dir A B p)) = G.endpoint (edge A B e) (dir A B e) ∧
    (time A B p).val < (time A B e).val := by
  cases he : split e <;> cases hp : split p <;>
    simp [predecessors, block, edge, dir, time, he, hp] at h ⊢
  · exact A.predecessor_local _ _ h
  · exact B.predecessor_local _ _ h

private theorem payload_eq (e : Event A B) (x : Fin (n+m) → Bit) :
    payload A B e x =
      (∑ i, sources A B e i * x i) + ∑ p, predecessors A B e p * payload A B p x := by
  rw [sum_split', sum_split']
  cases he : split e with
  | inl e =>
    simpa [sources, predecessors, block, payload, he] using A.payload_equation e (inLeft n m x)
  | inr e =>
    simpa [sources, predecessors, block, payload, he] using B.payload_equation e (inRight n m x)

private theorem dec_src_local (i j : Fin (n+m)) (h : decSrc A B i j ≠ 0) :
    fromSites sA sB j = fromSites tA tB i := by
  cases hi : split i <;> cases hj : split j <;>
    simp [decSrc, block, fromSites, hi, hj] at h ⊢
  · exact A.decoder_source_local _ _ h
  · exact B.decoder_source_local _ _ h

private theorem dec_event_local (i : Fin (n+m)) (e : Event A B) (h : decEv A B i e ≠ 0) :
    G.endpoint (edge A B e) (!(dir A B e)) = fromSites tA tB i := by
  cases hi : split i <;> cases he : split e <;>
    simp [decEv, block, fromSites, edge, dir, hi, he] at h ⊢
  · exact A.decoder_event_local _ _ h
  · exact B.decoder_event_local _ _ h

private theorem exact_dec (i : Fin (n+m)) (x : Fin (n+m) → Bit) :
    (∑ j, decSrc A B i j * x j) +
    (∑ e, decEv A B i e * payload A B e x) = x i := by
  rw [sum_split', sum_split']
  cases hi : split i with
  | inl j =>
    have hj : finSumFinEquiv (.inl j) = i := by
      simpa using (congrArg (finSumFinEquiv (m := n) (n := m)) hi).symm
    simpa [decSrc, decEv, block, payload, hi, hj] using A.exact_decoder j (inLeft n m x)
  | inr j =>
    have hj : finSumFinEquiv (.inr j) = i := by
      simpa using (congrArg (finSumFinEquiv (m := n) (n := m)) hi).symm
    simpa [decSrc, decEv, block, payload, hi, hj] using B.exact_decoder j (inRight n m x)

/-- Joined, independently named linear codes. The witness checks a UNIQUE
reservation on a true cable and its time residue. Direction is not part of
that reservation. No new intermediate vertex, source bit, or capacity. -/
noncomputable def merge (K : Nat)
    (paid : Function.Injective (fun e => (edge A B e, (time A B e).val % K))) :
    CausalBinaryCode G (fromSites sA sB) (fromSites tA tB) T where
  eventCount := A.eventCount+B.eventCount
  time := time A B
  edge := edge A B
  direction := dir A B
  sourceCoeff := sources A B
  predecessorCoeff := predecessors A B
  payload := payload A B
  source_local := sources_local A B
  predecessor_local := prior_local A B
  payload_equation := payload_eq A B
  decoderSourceCoeff := decSrc A B
  decoderEventCoeff := decEv A B
  decoder_source_local := dec_src_local A B
  decoder_event_local := dec_event_local A B
  exact_decoder := exact_dec A B
  fullDuplexBudget := by
    intro e p h
    exact paid (Prod.ext (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.1.val % K) h))

theorem merge_residue (K : Nat)
    (paid : Function.Injective (fun e => (edge A B e, (time A B e).val % K))) :
    Function.Injective (fun e => ((merge A B K paid).edge e, ((merge A B K paid).time e).val % K)) :=
  paid

#print axioms merge
#print axioms merge_residue
end V2.MergeCode
