import Algebra
import CodeAlgebra
import WireNetwork

/-!
Elementary CNOT expansion of the actual finite causal-code round maps.
This file does not replace causal source/history locality by a nonlocal payload oracle.
-/
namespace LiLi.CodeCircuit
open scoped BigOperators

abbrev Bit := ZMod 2

structure Gate (R : Type*) where
  control : R
  target : R
  distinct : control ≠ target

namespace Gate
variable {R : Type*} [DecidableEq R]

def swap (g : Gate R) : Gate R := ⟨g.target, g.control, g.distinct.symm⟩

def map {S : Type*} (f : R → S) (hf : Function.Injective f) (g : Gate R) : Gate S :=
  ⟨f g.control, f g.target, fun h => g.distinct (hf h)⟩

def apply (g : Gate R) (x : R → Bit) : R → Bit :=
  Function.update x g.target (x g.target + x g.control)

def execute : List (Gate R) → (R → Bit) → (R → Bit)
  | [], x => x
  | g :: gs, x => execute gs (g.apply x)

@[simp] theorem execute_nil (x : R → Bit) : execute [] x = x := rfl
@[simp] theorem execute_cons (g : Gate R) (gs : List (Gate R)) (x : R → Bit) :
    execute (g::gs) x = execute gs (g.apply x) := rfl

theorem execute_append (xs ys : List (Gate R)) (x : R → Bit) :
    execute (xs ++ ys) x = execute ys (execute xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [execute, ih]

end Gate

theorem bit_nonzero_eq_one (a : Bit) (h : a ≠ 0) : a = 1 := by
  have hl := ZMod.val_lt a
  have hn : a.val ≠ 0 := fun hz => h ((ZMod.val_eq_zero a).mp hz)
  have hv : a.val = 1 := by omega
  calc
    a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    _ = 1 := by rw [hv]; rfl

section Row
variable {R K : Type*} [DecidableEq R]
  (target : R) (reg : K → R) (hne : ∀ k, reg k ≠ target) (coeff : K → Bit)

/-- Zero coefficients generate no gate; a nonzero binary coefficient is one. -/
def rowGates : List K → List (Gate R)
  | [] => []
  | k :: ks => if coeff k = 0 then rowGates ks
    else ⟨reg k, target, hne k⟩ :: rowGates ks

/-- A local row-form addition is genuinely expanded into elementary CNOTs. -/
theorem execute_rowGates (ks : List K) (x : R → Bit) :
    Gate.execute (rowGates target reg hne coeff ks) x =
      Function.update x target (x target + (ks.map fun k => coeff k * x (reg k)).sum) := by
  induction ks generalizing x with
  | nil => simp [rowGates, Function.update_eq_self]
  | cons k ks ih =>
    by_cases hc : coeff k = 0
    · simp [rowGates, hc, ih]
    · have h1 := bit_nonzero_eq_one (coeff k) hc
      rw [rowGates, if_neg hc, Gate.execute_cons, ih]
      simp only [Gate.apply, Function.update_self, List.map_cons, List.sum_cons, h1, one_mul]
      have hs : (ks.map fun j => coeff j *
          Function.update x target (x target + x (reg k)) (reg j)).sum =
          (ks.map fun j => coeff j * x (reg j)).sum := by
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [Function.update_of_ne (hne j)]
      rw [hs, Function.update_idem]
      congr 1
      exact add_assoc _ _ _

theorem mem_rowGates {ks : List K} {g : Gate R}
    (hg : g ∈ rowGates target reg hne coeff ks) :
    ∃ k ∈ ks, coeff k ≠ 0 ∧ g.control = reg k ∧ g.target = target := by
  induction ks with
  | nil => simp [rowGates] at hg
  | cons k ks ih =>
    by_cases hc : coeff k = 0
    · simp only [rowGates, hc, ↓reduceIte] at hg
      obtain ⟨j,hj,hc',hco,hta⟩ := ih hg
      exact ⟨j,List.mem_cons_of_mem k hj,hc',hco,hta⟩
    · rw [rowGates, if_neg hc] at hg
      rcases List.mem_cons.mp hg with he | hr
      · subst g
        exact ⟨k,by simp,hc,rfl,rfl⟩
      · obtain ⟨j,hj,hc',hco,hta⟩ := ih hr
        exact ⟨j,List.mem_cons_of_mem k hj,hc',hco,hta⟩

end Row

section Batch
variable {R K J : Type*} [DecidableEq R]
  (target : J → R) (reg : J → K → R)
  (hne : ∀ j k e, reg j k ≠ target e) (coeff : J → K → Bit) (ks : List K)

def batchRows : List J → List (Gate R)
  | [] => []
  | j :: js => rowGates (target j) (reg j) (fun k => hne j k j) (coeff j) ks ++ batchRows js

/-- Arbitrarily many disjoint-control row additions are compiled by concatenating
actual elementary gate lists. Targets may repeat; the sum records multiplicity. -/
theorem execute_batchRows (js : List J) (x : R → Bit) (r : R) :
    Gate.execute (batchRows target reg hne coeff ks js) x r =
      x r + (js.map fun j => if target j = r then
        (ks.map fun k => coeff j k * x (reg j k)).sum else 0).sum := by
  induction js generalizing x with
  | nil => simp [batchRows]
  | cons j js ih =>
    rw [batchRows, Gate.execute_append, execute_rowGates]
    rw [ih]
    let f := (ks.map fun k => coeff j k * x (reg j k)).sum
    have hs : (js.map fun e => if target e = r then
        (ks.map fun k => coeff e k *
          Function.update x (target j) (x (target j) + f) (reg e k)).sum else 0).sum =
        (js.map fun e => if target e = r then
          (ks.map fun k => coeff e k * x (reg e k)).sum else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro e he
      congr 1
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [Function.update_of_ne (hne e k j)]
    change Function.update x (target j) (x (target j) + f) r + _ = _
    rw [hs]
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : target j = r
    · subst r
      simp only [Function.update_self, ↓reduceIte]
      exact add_assoc _ _ _
    · rw [Function.update_of_ne (Ne.symm hr), if_neg hr, zero_add]

theorem mem_batchRows {js : List J} {g : Gate R}
    (hg : g ∈ batchRows target reg hne coeff ks js) :
    ∃ j ∈ js, ∃ k ∈ ks, coeff j k ≠ 0 ∧ g.control = reg j k ∧ g.target = target j := by
  induction js with
  | nil => simp [batchRows] at hg
  | cons j js ih =>
    simp only [batchRows, List.mem_append] at hg
    rcases hg with hl | hr
    · obtain ⟨k,hk,hc,hco,hta⟩ := mem_rowGates _ _ _ _ hl
      exact ⟨j,by simp,k,hk,hc,hco,hta⟩
    · obtain ⟨e,he,k,hk,hc,hco,hta⟩ := ih hr
      exact ⟨e,List.mem_cons_of_mem j he,k,hk,hc,hco,hta⟩

end Batch

/-- Phases retain the actual physical edge identity of every cross gate. -/
inductive Phase (R E : Type*)
  | local (gates : List (Gate R))
  | cross (gates : List (Gate R × E))

namespace Phase
variable {R E V : Type*}

def gates : Phase R E → List (Gate R)
  | .local gs => gs
  | .cross gs => gs.map Prod.fst

def crossCount : Phase R E → ℕ
  | .local _ => 0
  | .cross _ => 1

def DisjointGates (g h : Gate R) : Prop :=
  g.control ≠ h.control ∧ g.control ≠ h.target ∧
  g.target ≠ h.control ∧ g.target ≠ h.target

/-- This is geometric metadata, with independent elementary obligations, not a
coding-rate or distance conclusion hidden inside a network definition. -/
def Valid (host : R → V) (endpoint : E → Bool → V) : Phase R E → Prop
  | .local gs => ∀ g ∈ gs, host g.control = host g.target
  | .cross gs =>
    (∀ p ∈ gs, ∃ b : Bool, host p.1.control = endpoint p.2 b ∧
      host p.1.target = endpoint p.2 (!b)) ∧
    gs.Pairwise (fun p q => DisjointGates p.1 q.1) ∧
    (gs.map Prod.snd).Nodup

def map {S : Type*} (f : R → S) (hf : Function.Injective f) : Phase R E → Phase S E
  | .local gs => .local (gs.map (Gate.map f hf))
  | .cross gs => .cross (gs.map fun p => (Gate.map f hf p.1,p.2))

@[simp] theorem gates_map {S : Type*} (f : R → S) (hf : Function.Injective f) (p : Phase R E) :
    (p.map f hf).gates = p.gates.map (Gate.map f hf) := by
  cases p <;> simp [map, gates, List.map_map]

@[simp] theorem crossCount_map {S : Type*} (f : R → S) (hf : Function.Injective f)
    (p : Phase R E) : (p.map f hf).crossCount = p.crossCount := by cases p <;> rfl

theorem valid_map {S : Type*} (f : R → S) (hf : Function.Injective f)
    (host : R → V) (host' : S → V) (he : ∀ r, host' (f r) = host r)
    (endpoint : E → Bool → V) {p : Phase R E} (hp : Valid host endpoint p) :
    Valid host' endpoint (p.map f hf) := by
  cases p with
  | «local» gs =>
    intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    simpa only [Gate.map, he] using hp g' hg'
  | cross gs =>
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hq
      obtain ⟨b,hb,ht⟩ := hp.1 q' hq'
      exact ⟨b, (he _).trans hb, (he _).trans ht⟩
    · rw [List.pairwise_map]
      apply hp.2.1.imp
      intro a b h
      exact ⟨fun he => h.1 (hf he), fun he => h.2.1 (hf he),
        fun he => h.2.2.1 (hf he), fun he => h.2.2.2 (hf he)⟩
    · simpa only [List.map_map, Function.comp_def] using hp.2.2

def reverse : Phase R E → Phase R E
  | .local gs => .local gs.reverse
  | .cross gs => .cross gs.reverse

def transpose : Phase R E → Phase R E
  | .local gs => .local (gs.reverse.map Gate.swap)
  | .cross gs => .cross (gs.reverse.map fun p => (Gate.swap p.1,p.2))

@[simp] theorem gates_reverse (p : Phase R E) : p.reverse.gates = p.gates.reverse := by
  cases p <;> simp [reverse, gates]

@[simp] theorem gates_transpose (p : Phase R E) :
    p.transpose.gates = p.gates.reverse.map Gate.swap := by
  cases p <;> simp [transpose, gates, List.map_map]

@[simp] theorem crossCount_reverse (p : Phase R E) : p.reverse.crossCount = p.crossCount := by
  cases p <;> rfl

@[simp] theorem crossCount_transpose (p : Phase R E) : p.transpose.crossCount = p.crossCount := by
  cases p <;> rfl

theorem DisjointGates.symm {g h : Gate R} (hd : DisjointGates g h) : DisjointGates h g :=
  ⟨hd.1.symm,hd.2.2.1.symm,hd.2.1.symm,hd.2.2.2.symm⟩

theorem DisjointGates.swap {g h : Gate R} (hd : DisjointGates g h) :
    DisjointGates g.swap h.swap := ⟨hd.2.2.2,hd.2.2.1,hd.2.1,hd.1⟩

theorem valid_reverse {host : R → V} {endpoint : E → Bool → V}
    {p : Phase R E} (hp : Valid host endpoint p) : Valid host endpoint p.reverse := by
  cases p with
  | «local» gs =>
    intro g hg
    exact hp g (List.mem_reverse.mp hg)
  | cross gs =>
    refine ⟨?_,?_,?_⟩
    · intro p hp'
      exact hp.1 p (List.mem_reverse.mp hp')
    · rw [List.pairwise_reverse]
      exact hp.2.1.imp (fun h => h.symm)
    · simpa only [List.map_reverse, List.nodup_reverse] using hp.2.2

theorem valid_transpose {host : R → V} {endpoint : E → Bool → V}
    {p : Phase R E} (hp : Valid host endpoint p) : Valid host endpoint p.transpose := by
  cases p with
  | «local» gs =>
    intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact (hp g' (List.mem_reverse.mp hg')).symm
  | cross gs =>
    refine ⟨?_,?_,?_⟩
    · intro p hp'
      obtain ⟨p',hmem,rfl⟩ := List.mem_map.mp hp'
      obtain ⟨b,hc,ht⟩ := hp.1 p' (List.mem_reverse.mp hmem)
      refine ⟨!b,ht,?_⟩
      simpa [Gate.swap] using hc
    · rw [List.pairwise_map, List.pairwise_reverse]
      exact hp.2.1.imp (fun h => h.symm.swap)
    · simpa only [List.map_map, Function.comp_def, List.map_reverse, List.nodup_reverse] using hp.2.2

end Phase

def flattenPhases {R E : Type*} (ps : List (Phase R E)) : List (Gate R) :=
  (ps.map Phase.gates).flatten

def countCrossPhases {R E : Type*} (ps : List (Phase R E)) : ℕ :=
  (ps.map Phase.crossCount).sum

def mapPhases {R S E : Type*} (f : R → S) (hf : Function.Injective f)
    (ps : List (Phase R E)) : List (Phase S E) := ps.map (Phase.map f hf)

@[simp] theorem flatten_mapPhases {R S E : Type*} (f : R → S) (hf : Function.Injective f)
    (ps : List (Phase R E)) :
    flattenPhases (mapPhases f hf ps) = (flattenPhases ps).map (Gate.map f hf) := by
  simp [flattenPhases, mapPhases, List.map_map, Function.comp_def]

@[simp] theorem count_mapPhases {R S E : Type*} (f : R → S) (hf : Function.Injective f)
    (ps : List (Phase R E)) : countCrossPhases (mapPhases f hf ps) = countCrossPhases ps := by
  simp [countCrossPhases, mapPhases, List.map_map, Function.comp_def]

def reversePhases {R E : Type*} (ps : List (Phase R E)) : List (Phase R E) :=
  ps.reverse.map Phase.reverse

def transposePhases {R E : Type*} (ps : List (Phase R E)) : List (Phase R E) :=
  ps.reverse.map Phase.transpose

@[simp] theorem flatten_reversePhases {R E : Type*} (ps : List (Phase R E)) :
    flattenPhases (reversePhases ps) = (flattenPhases ps).reverse := by
  simp [flattenPhases, reversePhases, List.map_map, List.reverse_flatten, List.map_reverse, Function.comp_def]

@[simp] theorem flatten_transposePhases {R E : Type*} (ps : List (Phase R E)) :
    flattenPhases (transposePhases ps) = (flattenPhases ps).reverse.map Gate.swap := by
  simp [flattenPhases, transposePhases, List.map_map, List.reverse_flatten, List.map_reverse, Function.comp_def]

@[simp] theorem count_reversePhases {R E : Type*} (ps : List (Phase R E)) :
    countCrossPhases (reversePhases ps) = countCrossPhases ps := by
  simp [countCrossPhases, reversePhases, List.map_map, List.map_reverse, Function.comp_def]

@[simp] theorem count_transposePhases {R E : Type*} (ps : List (Phase R E)) :
    countCrossPhases (transposePhases ps) = countCrossPhases ps := by
  simp [countCrossPhases, transposePhases, List.map_map, List.map_reverse, Function.comp_def]

section CausalRounds
open LiLi.InputFamily
open LiLi.CodeAlgebra

variable {V E I : Type*} [Fintype I] [DecidableEq I]
  {G : EdgeGraph V E} {source sink : I → V} {T : ℕ}
  (C : CausalBinaryCode G source sink T)

abbrev FormIndex := I ⊕ Event C

def formRegister : FormIndex C → Reg C
  | Sum.inl i => proxy C i
  | Sum.inr p => receiver C p

def formCoeff (e : Event C) : FormIndex C → Bit
  | Sum.inl i => C.sourceCoeff e i
  | Sum.inr p => C.predecessorCoeff e p

theorem form_ne_sender (e : Event C) (k : FormIndex C) (p : Event C) :
    formRegister C k ≠ sender C p := by
  cases k <;> simp [formRegister, proxy, receiver, sender]

noncomputable def localGates (t : ℕ) : List (Gate (Reg C)) :=
  batchRows (sender C) (fun _ => formRegister C) (form_ne_sender C)
    (fun e k => if (C.time e).val = t then formCoeff C e k else 0)
    Finset.univ.toList Finset.univ.toList

theorem sender_ne_receiver (e : Event C) (_k : Unit) (p : Event C) :
    sender C e ≠ receiver C p := by simp [sender, receiver]

noncomputable def crossGates (t : ℕ) : List (Gate (Reg C)) :=
  batchRows (receiver C) (fun e (_ : Unit) => sender C e)
    (sender_ne_receiver C)
    (fun e (_ : Unit) => if (C.time e).val = t then 1 else 0)
    [()] Finset.univ.toList

theorem sum_list_univ {K : Type*} [Fintype K] [DecidableEq K] (f : K → Bit) :
    (Finset.univ.toList.map f).sum = ∑ k, f k := by simp

theorem form_sum (e : Event C) (z : Workspace C) :
    (∑ k : FormIndex C, formCoeff C e k * z (formRegister C k)) = localForm C e z := by
  rw [localForm_apply]
  simp [Fintype.sum_sum_type, formCoeff, formRegister]

/-- The elementary local phase realizes exactly the sender-local row map. -/
theorem execute_localGates (t : ℕ) (z : Workspace C) :
    Gate.execute (localGates C t) z = localRoundMap C t z := by
  funext r
  rw [localGates, execute_batchRows]
  simp only [sum_list_univ]
  rcases r with i | (e | e)
  · change _ = localRoundMap C t z (proxy C i)
    rw [localRound_proxy]
    simp [sender, proxy, receiver]
  · change _ = localRoundMap C t z (sender C e)
    rw [localRound_sender]
    simp only [sender, Sum.inr.injEq, Sum.inl.injEq]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases ht : (C.time e).val = t
    · simp only [ht, ↓reduceIte]
      rw [form_sum]
    · simp [ht]
  · change _ = localRoundMap C t z (receiver C e)
    rw [localRound_receiver]
    simp [sender, proxy, receiver]

/-- The elementary cross phase realizes the simultaneous distinct-register transfers. -/
theorem execute_crossGates (t : ℕ) (z : Workspace C) :
    Gate.execute (crossGates C t) z = crossRoundMap C t z := by
  funext r
  rw [crossGates, execute_batchRows]
  simp only [sum_list_univ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases r with i | (e | e)
  · change _ = crossRoundMap C t z (proxy C i)
    rw [crossRound_proxy]
    simp [receiver, sender, proxy]
  · change _ = crossRoundMap C t z (sender C e)
    rw [crossRound_sender]
    simp [receiver, sender, proxy]
  · change _ = crossRoundMap C t z (receiver C e)
    rw [crossRound_receiver]
    simp only [receiver, Sum.inr.injEq]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp

noncomputable def roundGates (t : ℕ) : List (Gate (Reg C)) := localGates C t ++ crossGates C t

/-- Actual finite elementary gate list, with all local gates before a contiguous cross phase. -/
theorem execute_roundGates (t : ℕ) (z : Workspace C) :
    Gate.execute (roundGates C t) z = round C t z := by
  rw [roundGates, Gate.execute_append, execute_localGates, execute_crossGates]
  exact (round_apply C t z).symm

noncomputable def allGates : ℕ → List (Gate (Reg C))
  | 0 => []
  | n + 1 => allGates n ++ roundGates C n

theorem execute_allGates (n : ℕ) (z : Workspace C) :
    Gate.execute (allGates C n) z = allRounds C n z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [allGates, Gate.execute_append, ih, execute_roundGates, allRounds_succ]

/-- Every elementary gate of the compiler's local phase is at one physical host. -/
theorem localGates_local (t : ℕ) (g : Gate (Reg C)) (hg : g ∈ localGates C t) :
    host C g.control = host C g.target := by
  obtain ⟨e,he,k,hk,hc,hco,hta⟩ := mem_batchRows _ _ _ _ _ hg
  rw [hco, hta]
  have hc' : formCoeff C e k ≠ 0 := by
    intro hz
    simp [hz] at hc
  cases k with
  | inl i => exact source_gate_local C e i hc'
  | inr p => exact predecessor_gate_local C e p hc'

def crossGate (e : Event C) : Gate (Reg C) :=
  ⟨sender C e, receiver C e, CodeAlgebra.sender_ne_receiver C e e⟩

noncomputable def crossEvents (t : ℕ) : List (Event C) :=
  Finset.univ.toList.filter fun e => (C.time e).val = t

/-- Cross-layer gates retain an explicit, unique original event identity. -/
theorem crossGates_eq (t : ℕ) : crossGates C t = (crossEvents C t).map (crossGate C) := by
  unfold crossGates crossEvents
  generalize (Finset.univ : Finset (Event C)).toList = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases ht : (C.time e).val = t
    · simp [batchRows, rowGates, ht, ih, crossGate]
    · simp [batchRows, rowGates, ht, ih]

theorem crossEvents_nodup (t : ℕ) : (crossEvents C t).Nodup := by
  exact List.Nodup.filter _ (Finset.nodup_toList _)

theorem crossEvents_time (t : ℕ) (e : Event C) (h : e ∈ crossEvents C t) :
    (C.time e).val = t := by simpa [crossEvents] using h

/-- Endpoint labels refer to the original undirected edge; no host vertices are merged. -/
theorem crossGate_endpoints (e : Event C) :
    host C (crossGate C e).control = G.endpoint (C.edge e) (C.direction e) ∧
    host C (crossGate C e).target = G.endpoint (C.edge e) (!(C.direction e)) := by
  exact ⟨rfl,rfl⟩

noncomputable def localPhase (t : ℕ) : Phase (Reg C) E := .local (localGates C t)
noncomputable def crossPhase (t : ℕ) : Phase (Reg C) E :=
  .cross ((crossEvents C t).map fun e => (crossGate C e, C.edge e))

noncomputable def phases : ℕ → List (Phase (Reg C) E)
  | 0 => []
  | n + 1 => phases n ++ [localPhase C n, crossPhase C n]

theorem flatten_phases (n : ℕ) : flattenPhases (phases C n) = allGates C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [phases, flattenPhases, Phase.gates, localPhase, crossPhase, allGates,
      roundGates, crossGates_eq, ← ih]

theorem count_phases (n : ℕ) : countCrossPhases (phases C n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [phases, countCrossPhases, Phase.crossCount, localPhase, crossPhase] using
      (congrArg (fun x : ℕ => x + 1) ih)

theorem localPhase_valid (t : ℕ) : Phase.Valid (host C) G.endpoint (localPhase C t) :=
  localGates_local C t

theorem crossPhase_valid (hShared : C.SharedCapacity) (t : ℕ) :
    Phase.Valid (host C) G.endpoint (crossPhase C t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact ⟨C.direction e, (crossGate_endpoints C e).1, (crossGate_endpoints C e).2⟩
  · rw [List.pairwise_map]
    apply (crossEvents_nodup C t).pairwise_of_forall_ne
    intro e he p hp hne
    exact cross_pairs_disjoint C hne
  · simp only [List.map_map, Function.comp_def]
    apply List.Nodup.map_on _ (crossEvents_nodup C t)
    intro e he p hp hEdge
    apply cross_edge_unique C hShared _ hEdge
    apply Fin.ext
    exact (crossEvents_time C t e he).trans (crossEvents_time C t p hp).symm

theorem phases_valid (hShared : C.SharedCapacity) (n : ℕ) :
    ∀ p ∈ phases C n, Phase.Valid (host C) G.endpoint p := by
  induction n with
  | zero => simp [phases]
  | succ n ih =>
    intro p hp
    simp only [phases, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp
    · exact ih p hp
    · subst p; exact localPhase_valid C n
    · subst p; exact crossPhase_valid C hShared n

end CausalRounds

end LiLi.CodeCircuit
