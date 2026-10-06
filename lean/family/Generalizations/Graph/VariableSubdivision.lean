import InputFamily
import RoutingMetric
import Mathlib.Data.Fintype.Sigma

/-! Private edge paths of independently prescribed lengths a(e)+2. -/
namespace LiLi.Generalizations.Graph.VariableSubdivision
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators
variable {V E : Type*} (G : EdgeGraph V E) (a : E → ℕ)

abbrev Interior := Σ e : E, Fin (a e+1)
abbrev Vertex := V ⊕ Interior a
abbrev Edge := Σ e : E, Fin (a e+2)

def tail (e : Edge a) : Vertex (V := V) a :=
  if h : e.2.val = 0 then Sum.inl (G.endpoint e.1 false)
  else Sum.inr ⟨e.1,⟨e.2.val-1,by have := e.2.isLt; omega⟩⟩

def head (e : Edge a) : Vertex (V := V) a :=
  if h : e.2.val = a e.1+1 then Sum.inl (G.endpoint e.1 true)
  else Sum.inr ⟨e.1,⟨e.2.val,by have := e.2.isLt; omega⟩⟩

def first (e : E) : Edge a := ⟨e,0⟩
def last (e : E) : Edge a := ⟨e,Fin.last (a e+1)⟩
def before (e : E) (j : Fin (a e+1)) : Edge a := ⟨e,j.castSucc⟩
def after (e : E) (j : Fin (a e+1)) : Edge a := ⟨e,j.succ⟩

@[simp] theorem tail_first (e : E) : tail G a (first a e) = Sum.inl (G.endpoint e false) := by
  simp [tail,first]
@[simp] theorem head_last (e : E) : head G a (last a e) = Sum.inl (G.endpoint e true) := by
  simp [head,last]
@[simp] theorem head_before (e : E) (j : Fin (a e+1)) :
    head G a (before a e j) = Sum.inr ⟨e,j⟩ := by
  have h : j.val ≠ a e+1 := by omega
  simp [head,before,h]
@[simp] theorem tail_after (e : E) (j : Fin (a e+1)) :
    tail G a (after a e j) = Sum.inr ⟨e,j⟩ := by
  simp [tail,after]

theorem loopless (e : Edge a) : tail G a e ≠ head G a e := by
  intro he
  unfold tail head at he
  split_ifs at he with h₀ h₁
  · exact G.loopless e.1 (Sum.inl.inj he)
  · have hh := congrArg (fun z : Interior a => z.2.val) (Sum.inr.inj he)
    dsimp at hh
    omega

def graph : EdgeGraph (Vertex (V := V) a) (Edge a) where
  endpoint e b := if b then head G a e else tail G a e
  loopless e := loopless G a e

@[simp] theorem endpoint_false (e : Edge a) : (graph G a).endpoint e false = tail G a e := rfl
@[simp] theorem endpoint_true (e : Edge a) : (graph G a).endpoint e true = head G a e := rfl

theorem private_endpoint (e : Edge a) : ∃ b w, (graph G a).endpoint e b = Sum.inr w := by
  by_cases h : e.2.val = 0
  · refine ⟨true,⟨e.1,⟨e.2.val,by have := e.2.isLt; omega⟩⟩,?_⟩
    simp [graph,head,h]
  · refine ⟨false,⟨e.1,⟨e.2.val-1,by have := e.2.isLt; omega⟩⟩,?_⟩
    change tail G a e = _
    rw [tail,dif_neg h]

theorem tail_eq_original (e : Edge a) (v : V) :
    tail G a e = Sum.inl v ↔ e.2.val=0 ∧ G.endpoint e.1 false=v := by
  unfold tail
  split_ifs with h <;> simp [h]

theorem head_eq_original (e : Edge a) (v : V) :
    head G a e = Sum.inl v ↔ e.2.val=a e.1+1 ∧ G.endpoint e.1 true=v := by
  unfold head
  split_ifs with h <;> simp [h]

theorem tail_eq_interior (f : Edge a) (e : E) (j : Fin (a e+1)) :
    tail G a f = Sum.inr ⟨e,j⟩ ↔ f = after a e j := by
  constructor
  · intro h
    unfold tail at h
    split_ifs at h with h₀ <;> try contradiction
    have he := congrArg Sigma.fst (Sum.inr.inj h)
    obtain ⟨f,q⟩ := f
    dsimp at he
    subst f
    have hj := congrArg (fun z : Interior a => z.2.val) (Sum.inr.inj h)
    apply congrArg (fun x : Fin (a e+2) => (⟨e,x⟩ : Edge a))
    apply Fin.ext
    dsimp [after] at *
    omega
  · rintro rfl
    exact tail_after G a e j

theorem head_eq_interior (f : Edge a) (e : E) (j : Fin (a e+1)) :
    head G a f = Sum.inr ⟨e,j⟩ ↔ f = before a e j := by
  constructor
  · intro h
    unfold head at h
    split_ifs at h with h₁ <;> try contradiction
    have he := congrArg Sigma.fst (Sum.inr.inj h)
    obtain ⟨f,q⟩ := f
    dsimp at he
    subst f
    have hj := congrArg (fun z : Interior a => z.2.val) (Sum.inr.inj h)
    apply congrArg (fun x : Fin (a e+2) => (⟨e,x⟩ : Edge a))
    apply Fin.ext
    exact hj
  · rintro rfl
    exact head_before G a e j

@[simp] theorem edge_card [Fintype E] : Fintype.card (Edge a) = ∑ e, (a e+2) := by
  simp [Edge,Fintype.card_sigma]
@[simp] theorem vertex_card [Fintype V] [Fintype E] :
    Fintype.card (Vertex (V := V) a) = Fintype.card V + ∑ e, (a e+1) := by
  simp [Vertex,Interior,Fintype.card_sigma]

#print axioms loopless
#print axioms private_endpoint
end LiLi.Generalizations.Graph.VariableSubdivision
