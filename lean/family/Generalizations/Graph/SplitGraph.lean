import WireCode

/-!
# The actual control/target split of a circuit wire graph

Only incidence is used here. Coefficients and coding correctness are separate
obligations. Strand edges retain their original physical identities; the new
internal edges are indexed by gate occurrences.
-/

namespace LiLi.Generalizations.Graph.Split

open LiLi.WireNetwork LiLi.InputFamily

variable {N M : ℕ} (C : Circuit N M)

abbrev Vertex (_C : Circuit N M) := (Fin M × Bool) ⊕ (Fin N × Bool)
abbrev Edge := C.Edge ⊕ Fin M

def input (r : Fin N) : Vertex C := Sum.inr (r, false)
def output (r : Fin N) : Vertex C := Sum.inr (r, true)
def gate (q : Fin M) (side : Bool) : Vertex C := Sum.inl (q, side)

/-- False is the control port and true is the target port. -/
def port (q : Fin M) (r : Fin N) : Vertex C :=
  gate C q (if r = C.control q then false else true)

def project : Vertex C → C.Vertex
  | Sum.inl (q, _) => C.gate q
  | Sum.inr p => Sum.inr p

def liftEndpoint (r : Fin N) : C.Vertex → Vertex C
  | Sum.inl q => port C q r
  | Sum.inr p => Sum.inr p

noncomputable def wireTail (e : C.Edge) : Vertex C := liftEndpoint C e.1 (C.tail e)
noncomputable def wireHead (e : C.Edge) : Vertex C := liftEndpoint C e.1 (C.head e)

@[simp] theorem project_liftEndpoint (r : Fin N) (v : C.Vertex) :
    project C (liftEndpoint C r v) = v := by
  cases v <;> rfl

@[simp] theorem project_wireTail (e : C.Edge) :
    project C (wireTail C e) = C.tail e := project_liftEndpoint C _ _

@[simp] theorem project_wireHead (e : C.Edge) :
    project C (wireHead C e) = C.head e := project_liftEndpoint C _ _

@[simp] theorem project_gate (q : Fin M) (side : Bool) :
    project C (gate C q side) = C.gate q := rfl

@[simp] theorem project_input (r : Fin N) : project C (input C r) = C.input r := rfl
@[simp] theorem project_output (r : Fin N) : project C (output C r) = C.output r := rfl

noncomputable def tail : Edge C → Vertex C
  | Sum.inl e => wireTail C e
  | Sum.inr q => gate C q false

noncomputable def head : Edge C → Vertex C
  | Sum.inl e => wireHead C e
  | Sum.inr q => gate C q true

theorem loop_free (e : Edge C) : tail C e ≠ head C e := by
  cases e with
  | inl e =>
    intro h
    have hp := congrArg (project C) h
    exact C.loop_free e (by simpa [tail, head] using hp)
  | inr q => simp [tail, head, gate]

noncomputable def graph : EdgeGraph (Vertex C) (Edge C) where
  endpoint e b := if b then head C e else tail C e
  loopless e := loop_free C e

@[simp] theorem graph_tail (e : Edge C) : (graph C).endpoint e false = tail C e := rfl
@[simp] theorem graph_head (e : Edge C) : (graph C).endpoint e true = head C e := rfl

def register : Vertex C → Fin N
  | Sum.inl (q, false) => C.control q
  | Sum.inl (q, true) => C.target q
  | Sum.inr (r, _) => r

theorem register_port (q : Fin M) (r : Fin N)
    (h : C.control q = r ∨ C.target q = r) : register C (port C q r) = r := by
  rcases h with h | h
  · subst r
    simp [register, port, gate]
  · subst r
    simp [register, port, gate, (C.distinct q).symm]

@[simp] theorem register_wireTail (e : C.Edge) : register C (wireTail C e) = e.1 := by
  unfold wireTail Circuit.tail
  split_ifs with h
  · rfl
  · exact register_port C _ _ (C.occurrence_touches _ _)

@[simp] theorem register_wireHead (e : C.Edge) : register C (wireHead C e) = e.1 := by
  unfold wireHead Circuit.head
  split_ifs with h
  · exact register_port C _ _ (C.occurrence_touches _ _)
  · rfl

theorem same_register_tail_injective (a b : C.Edge) (hr : a.1 = b.1)
    (h : C.tail a = C.tail b) : a = b := by
  rcases a with ⟨r, i⟩
  rcases b with ⟨s, j⟩
  dsimp only at hr
  subst s
  unfold Circuit.tail at h
  dsimp only at h
  split_ifs at h with hi hj hj
  · congr 1
    apply Fin.ext
    omega
  · simp [Circuit.input, Circuit.gate] at h
  · simp [Circuit.input, Circuit.gate] at h
  · have ho := (C.occurrence r).injective (Sum.inl.inj h)
    have hv := congrArg Fin.val ho
    congr 1
    apply Fin.ext
    change i.val - 1 = j.val - 1 at hv
    omega

theorem wireTail_injective : Function.Injective (wireTail C) := by
  intro a b h
  apply same_register_tail_injective C a b
  · simpa using congrArg (register C) h
  · simpa using congrArg (project C) h

theorem no_parallel (a b : Edge C)
    (h : (tail C a = tail C b ∧ head C a = head C b) ∨
      (tail C a = head C b ∧ head C a = tail C b)) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rcases h with h | h
      · exact congrArg Sum.inl (wireTail_injective C h.1)
      · have h₁ := congrArg (project C) h.1
        have h₂ := congrArg (project C) h.2
        simp only [tail, head, project_wireTail, project_wireHead] at h₁ h₂
        have ha := C.temporal_edge a
        have hb := C.temporal_edge b
        rw [h₁, h₂] at ha
        exact (Nat.lt_asymm ha hb).elim
    | inr q =>
      have hp : C.tail a = C.head a := by
        rcases h with h | h
        · have h₁ := congrArg (project C) h.1
          have h₂ := congrArg (project C) h.2
          simpa only [tail, head, project_wireTail, project_wireHead, project_gate] using
            h₁.trans h₂.symm
        · have h₁ := congrArg (project C) h.1
          have h₂ := congrArg (project C) h.2
          simpa only [tail, head, project_wireTail, project_wireHead, project_gate] using
            h₁.trans h₂.symm
      exact (C.loop_free a hp).elim
  | inr q =>
    cases b with
    | inl b =>
      have hp : C.tail b = C.head b := by
        rcases h with h | h
        · have h₁ := congrArg (project C) h.1
          have h₂ := congrArg (project C) h.2
          simpa only [tail, head, project_wireTail, project_wireHead, project_gate] using
            h₁.symm.trans h₂
        · have h₁ := congrArg (project C) h.1
          have h₂ := congrArg (project C) h.2
          simpa only [tail, head, project_wireTail, project_wireHead, project_gate] using
            h₂.symm.trans h₁
      exact (C.loop_free b hp).elim
    | inr p =>
      rcases h with h | h
      · have hq : q = p := congrArg Prod.fst (Sum.inl.inj h.1)
        exact congrArg Sum.inr hq
      · simp [tail, head, gate] at h

theorem simple_incidence (a b : Edge C)
    (h : (((graph C).endpoint a false = (graph C).endpoint b false ∧
       (graph C).endpoint a true = (graph C).endpoint b true) ∨
      ((graph C).endpoint a false = (graph C).endpoint b true ∧
       (graph C).endpoint a true = (graph C).endpoint b false))) : a = b :=
  no_parallel C a b h

theorem terminals_injective : Function.Injective (fun p : Fin N × Bool =>
    if p.2 then output C p.1 else input C p.1) := by
  intro a b h
  have hp := congrArg (project C) h
  cases a with | mk a u =>
    cases b with | mk b v =>
      cases u <;> cases v <;> simp_all [input, output]

theorem vertex_count : Fintype.card (Vertex C) = 2 * M + 2 * N := by
  simp [Vertex, Nat.mul_comm]

theorem edge_count : Fintype.card (Edge C) = 3 * M + N := by
  simp only [Edge, Fintype.card_sum, Fintype.card_fin, C.edge_count]
  omega

#print axioms loop_free
#print axioms simple_incidence
#print axioms terminals_injective

end LiLi.Generalizations.Graph.Split
