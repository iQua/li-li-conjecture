import InputFamily
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Product-distance geometry

This file works on the actual `physicalProduct` vertices, edges and deleted
cut. It must not assume the claimed product distance as a packaged premise.
The first normalization removes the private cut-path stubs by an explicit
retraction, producing a genuine shorter-or-equal core-product walk.
-/

namespace LiLi.InputFamilyDistance

open LiLi.InputFamily

/-- A map taking every source edge either to an edge or to a point sends every
finite undirected walk to an actual walk of no greater length. -/
theorem retract_walk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (edge_map : ∀ {u v}, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    {u v : V} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_refl _⟩
  | @cons u v w huv p ih =>
    obtain ⟨q,hq⟩ := ih
    rcases edge_map huv with heq | hadj
    · rw [heq]
      exact ⟨q, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · exact ⟨.cons hadj q, by simpa using Nat.add_le_add_right hq 1⟩

variable {d k : ℕ} (B : ColoredCover d k)
variable {V W F E : Type*}

abbrev CoreVertex := (Fin B.nLeft × V) ⊕ (Fin B.nRight × W)
abbrev CoreEdge := Fin B.nRight × E

def coreProduct (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) :
    EdgeGraph (CoreVertex (V := V) (W := W) B) (CoreEdge (E := E) B) where
  endpoint p b := innerEmbedding B arc p.1 (inner.endpoint p.2 b)
  loopless p := mapped_inner_edge_loopless B arc harc inner p.1 p.2

def coreCut (F₂ : Set E) : Set (CoreEdge (E := E) B) := {p | p.2 ∈ F₂}

/-- Every surviving cut stub is attached at its true endpoint, because the
first segment at the false endpoint is precisely the deleted segment. -/
def retractStub (cutEndpoint : F → Bool → V) (A : ℕ) :
    PhysicalProductVertex B V W F A → CoreVertex (V := V) (W := W) B
  | Sum.inl v => v
  | Sum.inr (l,f,_) => Sum.inl (l,cutEndpoint f true)

theorem retractStub_cutPathVertex (cutEndpoint : F → Bool → V) (A : ℕ)
    (l : Fin B.nLeft) (f : F) (p : Fin (A+2)) (hp : p.val ≠ 0) :
    retractStub (W := W) B cutEndpoint A (cutPathVertex B cutEndpoint A l f p) =
      Sum.inl (l,cutEndpoint f true) := by
  unfold cutPathVertex
  split_ifs with hz hend
  · exact False.elim (hp hz)
  · rfl
  · rfl

theorem first_cut_segment_mem [Fintype F] [Fintype E]
    (F₂ : Set E) (A : ℕ) (l : Fin B.nLeft) (f : F) :
    (Sum.inl (l,f,(0 : Fin (A+1))) : PhysicalProductEdge B F E A) ∈
      physicalCut (F := F) B F₂ A := by
  classical
  exact Finset.mem_map.mpr ⟨Sum.inl (l,f), Finset.mem_univ _, rfl⟩

theorem inner_cut_segment_mem [Fintype F] [Fintype E]
    (F₂ : Set E) (A : ℕ) (r : Fin B.nRight) (e : E) (he : e ∈ F₂) :
    (Sum.inr (r,e) : PhysicalProductEdge B F E A) ∈
      physicalCut (F := F) B F₂ A := by
  classical
  exact Finset.mem_map.mpr ⟨Sum.inr (r,⟨e,he⟩), Finset.mem_univ _, rfl⟩

theorem surviving_cut_index_ne_zero [Fintype F] [Fintype E]
    (F₂ : Set E) (A : ℕ) (l : Fin B.nLeft) (f : F) (j : Fin (A+1))
    (h : (Sum.inl (l,f,j) : PhysicalProductEdge B F E A) ∉
      physicalCut (F := F) B F₂ A) : j.val ≠ 0 := by
  intro hj
  have hj' : j = 0 := Fin.ext hj
  subst j
  exact h (first_cut_segment_mem B F₂ A l f)

theorem surviving_inner_not_cut [Fintype F] [Fintype E]
    (F₂ : Set E) (A : ℕ) (r : Fin B.nRight) (e : E)
    (h : (Sum.inr (r,e) : PhysicalProductEdge B F E A) ∉
      physicalCut (F := F) B F₂ A) : e ∉ F₂ := by
  intro he
  exact h (inner_cut_segment_mem B F₂ A r e he)

/-- Every actual undeleted product edge retracts to either an undeleted inner
copy edge or a point. No cut-stub connection between outer vertices is assumed. -/
theorem physical_edge_retract [Fintype F] [Fintype E]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V) (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (A : ℕ)
    {u v : PhysicalProductVertex B V W F A}
    (h : ((physicalProduct B arc harc cutEndpoint hcut inner A).deleted
      (↑(physicalCut (F := F) B F₂ A))).Adj u v) :
    retractStub B cutEndpoint A u = retractStub B cutEndpoint A v ∨
      ((coreProduct B arc harc inner).deleted (coreCut B F₂)).Adj
        (retractStub B cutEndpoint A u) (retractStub B cutEndpoint A v) := by
  rcases h with ⟨e,he,h | h⟩ <;> rcases h with ⟨rfl,rfl⟩
  · rcases e with ⟨l,f,j⟩ | ⟨r,e⟩
    · left
      have hj := surviving_cut_index_ne_zero B F₂ A l f j he
      change retractStub B cutEndpoint A (cutPathVertex B cutEndpoint A l f j.castSucc) =
        retractStub B cutEndpoint A (cutPathVertex B cutEndpoint A l f j.succ)
      rw [retractStub_cutPathVertex B cutEndpoint A l f j.castSucc hj,
        retractStub_cutPathVertex B cutEndpoint A l f j.succ (by simp)]
    · right
      exact ⟨(r,e), surviving_inner_not_cut B F₂ A r e he, Or.inl ⟨rfl,rfl⟩⟩
  · rcases e with ⟨l,f,j⟩ | ⟨r,e⟩
    · left
      have hj := surviving_cut_index_ne_zero B F₂ A l f j he
      change retractStub B cutEndpoint A (cutPathVertex B cutEndpoint A l f j.succ) =
        retractStub B cutEndpoint A (cutPathVertex B cutEndpoint A l f j.castSucc)
      rw [retractStub_cutPathVertex B cutEndpoint A l f j.succ (by simp),
        retractStub_cutPathVertex B cutEndpoint A l f j.castSucc hj]
    · right
      exact ⟨(r,e), surviving_inner_not_cut B F₂ A r e he, Or.inr ⟨rfl,rfl⟩⟩

/-- Arbitrary undirected deleted-product walks, including all backtracking,
have a genuine core-product representative no longer than the original. -/
theorem physical_walk_to_core [Fintype F] [Fintype E]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V) (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (A : ℕ)
    {u v : PhysicalProductVertex B V W F A}
    (p : ((physicalProduct B arc harc cutEndpoint hcut inner A).deleted
      (↑(physicalCut (F := F) B F₂ A))).Walk u v) :
    ∃ q : ((coreProduct B arc harc inner).deleted (coreCut B F₂)).Walk
      (retractStub B cutEndpoint A u) (retractStub B cutEndpoint A v), q.length ≤ p.length :=
  retract_walk (retractStub B cutEndpoint A)
    (physical_edge_retract B arc harc cutEndpoint hcut inner F₂ A) p

/-! ## Exact zero-connector lift and weighted cycle erasure -/

def weightedLength {X : Type*} {G : SimpleGraph X} (weight : X → X → ℕ)
    {u v : X} (p : G.Walk u v) : ℕ :=
  (p.darts.map fun d => weight d.fst d.snd).sum

@[simp] theorem weightedLength_nil {X : Type*} {G : SimpleGraph X}
    (weight : X → X → ℕ) (u : X) : weightedLength weight (G := G) (.nil (u := u)) = 0 := rfl

@[simp] theorem weightedLength_cons {X : Type*} {G : SimpleGraph X}
    (weight : X → X → ℕ) {u v w : X} (h : G.Adj u v) (p : G.Walk v w) :
    weightedLength weight (.cons h p) = weight u v + weightedLength weight p := rfl

@[simp] theorem weightedLength_append {X : Type*} {G : SimpleGraph X}
    (weight : X → X → ℕ) {u v w : X} (p : G.Walk u v) (q : G.Walk v w) :
    weightedLength weight (p.append q) = weightedLength weight p + weightedLength weight q := by
  simp [weightedLength, SimpleGraph.Walk.darts_append]

theorem nat_sum_le_of_sublist {xs ys : List ℕ} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [List.sum_cons]; omega
  | cons_cons a h ih => simp only [List.sum_cons]; omega

theorem weightedLength_bypass_le {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (weight : X → X → ℕ) {u v : X} (p : G.Walk u v) :
    weightedLength weight p.bypass ≤ weightedLength weight p := by
  exact nat_sum_le_of_sublist (p.darts_bypass_sublist_darts.map _)

def expandedGraph (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) :
    SimpleGraph (ExpandedProductVertex B V W) where
  Adj u v :=
    (∃ r x y, u = Sum.inr (r,x) ∧ v = Sum.inr (r,y) ∧ (inner.deleted F₂).Adj x y) ∨
    connector B arc u v ∨ connector B arc v u
  symm := ⟨by
    intro u v h
    rcases h with ⟨r,x,y,hu,hv,hxy⟩ | h | h
    · exact Or.inl ⟨r,y,x,hv,hu,hxy.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨r,x,y,hx,hy,hxy⟩ | h | h
    · have hxy' : x = y := (Prod.mk.inj (Sum.inr.inj (hx.symm.trans hy))).2
      exact hxy.ne hxy'
    · rcases h with ⟨r,j,b,hu,hv⟩
      have hh := hu.symm.trans hv
      cases hh
    · rcases h with ⟨r,j,b,hu,hv⟩
      have hh := hu.symm.trans hv
      cases hh⟩

def representative : CoreVertex (V := V) (W := W) B → ExpandedProductVertex B V W
  | Sum.inl lv => Sum.inl lv
  | Sum.inr (r,w) => Sum.inr (r,Sum.inr w)

/-- Physical inner-copy steps cost one; the explicit interface connectors
cost zero. Their incidence endpoints remain distinct vertices. -/
def physicalWeight : ExpandedProductVertex B V W → ExpandedProductVertex B V W → ℕ
  | Sum.inr _, Sum.inr _ => 1
  | _, _ => 0

theorem connector_lift_to (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (u : ExpandedProductVertex B V W) :
    ∃ p : (expandedGraph B arc inner F₂).Walk
      (representative B (collapseVertex B arc u)) u,
      weightedLength (physicalWeight B) p = 0 := by
  rcases u with lv | ⟨r, ⟨j,b⟩ | w⟩
  · exact ⟨.nil,rfl⟩
  · have h : (expandedGraph B arc inner F₂).Adj
        (representative B (collapseVertex B arc (Sum.inr (r,Sum.inl (j,b)))))
        (Sum.inr (r,Sum.inl (j,b))) :=
      Or.inr (Or.inl ⟨r,j,b,rfl,rfl⟩)
    exact ⟨.cons h .nil,rfl⟩
  · exact ⟨.nil,rfl⟩

theorem connector_lift_from (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (u : ExpandedProductVertex B V W) :
    ∃ p : (expandedGraph B arc inner F₂).Walk u
      (representative B (collapseVertex B arc u)),
      weightedLength (physicalWeight B) p = 0 := by
  rcases u with lv | ⟨r, ⟨j,b⟩ | w⟩
  · exact ⟨.nil,rfl⟩
  · have h : (expandedGraph B arc inner F₂).Adj
        (Sum.inr (r,Sum.inl (j,b)))
        (representative B (collapseVertex B arc (Sum.inr (r,Sum.inl (j,b))))) :=
      Or.inr (Or.inr ⟨r,j,b,rfl,rfl⟩)
    exact ⟨.cons h .nil,rfl⟩
  · exact ⟨.nil,rfl⟩

theorem lift_inner_adjacency (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (r : Fin B.nRight) {x y : (Fin k × Bool) ⊕ W} (hxy : (inner.deleted F₂).Adj x y) :
    ∃ p : (expandedGraph B arc inner F₂).Walk
      (representative B (innerEmbedding B arc r x))
      (representative B (innerEmbedding B arc r y)),
      weightedLength (physicalWeight B) p = 1 := by
  obtain ⟨left,hl⟩ := connector_lift_to B arc inner F₂ (Sum.inr (r,x))
  obtain ⟨right,hr⟩ := connector_lift_from B arc inner F₂ (Sum.inr (r,y))
  dsimp only [collapseVertex] at left right hl hr
  have hedge : (expandedGraph B arc inner F₂).Adj (Sum.inr (r,x)) (Sum.inr (r,y)) :=
    Or.inl ⟨r,x,y,rfl,rfl,hxy⟩
  refine ⟨left.append ((SimpleGraph.Walk.cons hedge .nil).append right), ?_⟩
  simp [hl,hr,physicalWeight]

theorem core_adjacency_lift (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    {u v : CoreVertex (V := V) (W := W) B}
    (h : ((coreProduct B arc harc inner).deleted (coreCut B F₂)).Adj u v) :
    ∃ p : (expandedGraph B arc inner F₂).Walk (representative B u) (representative B v),
      weightedLength (physicalWeight B) p = 1 := by
  rcases h with ⟨⟨r,e⟩,he,h | h⟩ <;> rcases h with ⟨rfl,rfl⟩
  · exact lift_inner_adjacency B arc inner F₂ r ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
  · exact lift_inner_adjacency B arc inner F₂ r ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩

/-- Actual arbitrary core-product walks lift to the expanded graph with
exactly the same physical cost. No simplicity or direction is assumed. -/
theorem core_walk_to_expanded (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    {u v : CoreVertex (V := V) (W := W) B}
    (p : ((coreProduct B arc harc inner).deleted (coreCut B F₂)).Walk u v) :
    ∃ q : (expandedGraph B arc inner F₂).Walk (representative B u) (representative B v),
      weightedLength (physicalWeight B) q = p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | cons huv p ih =>
    obtain ⟨first,hfirst⟩ := core_adjacency_lift B arc harc inner F₂ huv
    obtain ⟨rest,hrest⟩ := ih
    refine ⟨first.append rest,?_⟩
    simp [hfirst,hrest,Nat.add_comm]

/-- Cycle erasure is justified for the zero-connector metric too: bypassing
repeated vertices takes a sublist of darts, so cannot increase physical cost. -/
theorem physical_walk_to_simple_expanded [Fintype F] [Fintype E]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V) (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (A : ℕ)
    {u v : PhysicalProductVertex B V W F A}
    (p : ((physicalProduct B arc harc cutEndpoint hcut inner A).deleted
      (↑(physicalCut (F := F) B F₂ A))).Walk u v) :
    ∃ q : (expandedGraph B arc inner F₂).Walk
      (representative B (retractStub B cutEndpoint A u))
      (representative B (retractStub B cutEndpoint A v)),
      q.IsPath ∧ weightedLength (physicalWeight B) q ≤ p.length := by
  classical
  obtain ⟨core,hcore⟩ := physical_walk_to_core B arc harc cutEndpoint hcut inner F₂ A p
  obtain ⟨expanded,hexpanded⟩ := core_walk_to_expanded B arc harc inner F₂ core
  refine ⟨expanded.bypass,expanded.bypass_isPath,?_⟩
  exact (weightedLength_bypass_le (physicalWeight B) expanded).trans
    (hexpanded ▸ hcore)

/-! ## Incidence projection with exact connector accounting -/

def incidenceVertex : ExpandedProductVertex B V W → (Fin B.nLeft ⊕ Fin B.nRight)
  | Sum.inl (l,_) => Sum.inl l
  | Sum.inr (r,_) => Sum.inr r

def connectorWeight : ExpandedProductVertex B V W → ExpandedProductVertex B V W → ℕ
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1
  | _, _ => 0

theorem connector_incidence (arc : Fin d → Bool → V)
    {u v : ExpandedProductVertex B V W} (h : connector B arc u v) :
    B.graph.Adj (incidenceVertex B u) (incidenceVertex B v) := by
  rcases h with ⟨r,j,b,rfl,rfl⟩
  refine ⟨(B.edgeEquiv.symm (r,j)).2, ?_⟩
  exact congrArg Prod.fst (B.edgeEquiv.apply_symm_apply (r,j))

theorem expanded_incidence_step (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    {u v : ExpandedProductVertex B V W} (h : (expandedGraph B arc inner F₂).Adj u v) :
    (incidenceVertex B u = incidenceVertex B v ∧ connectorWeight B u v = 0) ∨
    (B.graph.Adj (incidenceVertex B u) (incidenceVertex B v) ∧ connectorWeight B u v = 1) := by
  rcases h with ⟨r,x,y,rfl,rfl,hxy⟩ | h | h
  · exact Or.inl ⟨rfl,rfl⟩
  · right
    refine ⟨connector_incidence B arc h,?_⟩
    rcases h with ⟨r,j,b,rfl,rfl⟩
    rfl
  · right
    refine ⟨(connector_incidence B arc h).symm,?_⟩
    rcases h with ⟨r,j,b,rfl,rfl⟩
    rfl

theorem exact_stuttering_walk_map {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : X → Y) (weight : X → X → ℕ)
    (edge_map : ∀ {u v}, G.Adj u v →
      (f u = f v ∧ weight u v = 0) ∨ (H.Adj (f u) (f v) ∧ weight u v = 1))
    {u v : X} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v), q.length = weightedLength weight p := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons u v w huv p ih =>
    obtain ⟨q,hq⟩ := ih
    rcases edge_map huv with ⟨heq,hw⟩ | ⟨hadj,hw⟩
    · rw [heq]
      exact ⟨q, by simp [hw,hq]⟩
    · exact ⟨.cons hadj q, by simp [hw,hq,Nat.add_comm]⟩

/-- Zero-connector crossings project to genuine incidence edges; physical
inner-copy steps stutter. The projected length is exactly the crossing count. -/
theorem expanded_walk_to_incidence (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    {u v : ExpandedProductVertex B V W} (p : (expandedGraph B arc inner F₂).Walk u v) :
    ∃ q : B.graph.Walk (incidenceVertex B u) (incidenceVertex B v),
      q.length = weightedLength (connectorWeight B) p :=
  exact_stuttering_walk_map (incidenceVertex B) (connectorWeight B)
    (expanded_incidence_step B arc inner F₂) p

theorem own_pair_incidence_closed (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (l : Fin B.nLeft) (s t : V)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl (l,s)) (Sum.inl (l,t))) :
    ∃ q : B.graph.Walk (Sum.inl l) (Sum.inl l),
      q.length = weightedLength (connectorWeight B) p :=
  expanded_walk_to_incidence B arc inner F₂ p

theorem connector_unique_outer (arc : Fin d → Bool → V)
    {u u' v : ExpandedProductVertex B V W}
    (h : connector B arc u v) (h' : connector B arc u' v) : u = u' := by
  rcases h with ⟨r,j,b,rfl,hv⟩
  rcases h' with ⟨r',j',b',rfl,hv'⟩
  have he := hv.symm.trans hv'
  simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  rfl

theorem outer_inner_adj_connector (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (lv : Fin B.nLeft × V) (rx : Fin B.nRight × ((Fin k × Bool) ⊕ W))
    (h : (expandedGraph B arc inner F₂).Adj (Sum.inl lv) (Sum.inr rx)) :
    connector B arc (Sum.inl lv) (Sum.inr rx) := by
  rcases h with ⟨r,x,y,hx,hy,hxy⟩ | h | h
  · cases hx
  · exact h
  · rcases h with ⟨r,j,b,hx,hy⟩
    cases hx

theorem no_outer_outer_edge (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (a b : Fin B.nLeft × V) :
    ¬ (expandedGraph B arc inner F₂).Adj (Sum.inl a) (Sum.inl b) := by
  intro h
  rcases h with ⟨r,x,y,hx,hy,hxy⟩ | h | h
  · cases hx
  · rcases h with ⟨r,j,b,hx,hy⟩
    cases hy
  · rcases h with ⟨r,j,b,hx,hy⟩
    cases hy

theorem no_outer_inner_outer_path (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (a b : Fin B.nLeft × V) (rx : Fin B.nRight × ((Fin k × Bool) ⊕ W))
    {z : ExpandedProductVertex B V W}
    (h₁ : (expandedGraph B arc inner F₂).Adj (Sum.inl a) (Sum.inr rx))
    (h₂ : (expandedGraph B arc inner F₂).Adj (Sum.inr rx) (Sum.inl b))
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl b) z) :
    ¬ (SimpleGraph.Walk.cons h₁ (.cons h₂ p)).IsPath := by
  intro hp
  have heq := connector_unique_outer B arc
    (outer_inner_adj_connector B arc inner F₂ a rx h₁)
    (outer_inner_adj_connector B arc inner F₂ b rx h₂.symm)
  have hno := ((SimpleGraph.Walk.cons_isPath_iff h₁ (.cons h₂ p)).mp hp).2
  apply hno
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
  apply Or.inr
  rw [heq]
  exact p.start_mem_support

def innerStart : ExpandedProductVertex B V W → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- A simple path ending in an outer copy needs a positive physical step
inside each inner visit. This proves the factor-two connector bound directly
from the unique connector of each inner terminal, not as a path hypothesis. -/
theorem connector_count_le_twice_physical (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (last : Fin B.nLeft × V) {u : ExpandedProductVertex B V W}
    (p : (expandedGraph B arc inner F₂).Walk u (Sum.inl last)) (hp : p.IsPath) :
    weightedLength (connectorWeight B) p ≤
      2 * weightedLength (physicalWeight B) p + innerStart B u := by
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing u p with
  | h n ih =>
    cases p with
    | nil => simp [weightedLength,innerStart]
    | @cons u v z huv p =>
      have hp' := hp.of_cons
      cases u with
      | inr rx =>
        have hsmall : p.length < n := by simp only [SimpleGraph.Walk.length_cons] at hn; omega
        have hbound := ih p.length hsmall p hp' rfl
        cases v with
        | inl lv => simpa [connectorWeight,physicalWeight,innerStart,Nat.add_comm] using
            Nat.add_le_add_left hbound 1
        | inr rx' =>
          simp only [weightedLength_cons,connectorWeight,physicalWeight,innerStart] at hbound ⊢
          omega
      | inl lv =>
        cases v with
        | inl lv' => exact False.elim (no_outer_outer_edge B arc inner F₂ lv lv' huv)
        | inr rx =>
          cases p with
          | @cons _ w _ hvw p =>
            cases w with
            | inl lv' => exact (no_outer_inner_outer_path B arc inner F₂ lv lv' rx huv hvw p hp).elim
            | inr rx' =>
              have hsmall : p.length < n := by simp only [SimpleGraph.Walk.length_cons] at hn; omega
              have hbound := ih p.length hsmall p hp'.of_cons rfl
              simp only [weightedLength_cons,connectorWeight,physicalWeight,innerStart] at hbound ⊢
              omega

theorem outer_connector_count_le_twice_physical (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (first last : Fin B.nLeft × V)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl first) (Sum.inl last)) (hp : p.IsPath) :
    weightedLength (connectorWeight B) p ≤ 2 * weightedLength (physicalWeight B) p := by
  simpa [innerStart] using connector_count_le_twice_physical B arc inner F₂ last p hp

/-! ## The high-girth alternative is derived on the actual incidence trace -/

def traceGraph {X : Type*} {G : SimpleGraph X} {u v : X} (p : G.Walk u v) :
    SimpleGraph X where
  Adj a b := G.Adj a b ∧ s(a,b) ∈ p.edges
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨by intro a h; exact h.1.ne rfl⟩

def traceInclusion {X : Type*} {G : SimpleGraph X} {u v : X} (p : G.Walk u v) :
    traceGraph p →g G where
  toFun := id
  map_rel' := fun h => h.1

theorem trace_walk_edges_subset {X : Type*} {G : SimpleGraph X} {u v : X}
    (p : G.Walk u v) {a b : X} (q : (traceGraph p).Walk a b) : q.edges ⊆ p.edges := by
  induction q with
  | nil => simp
  | cons hab q ih =>
    intro e he
    simp only [SimpleGraph.Walk.edges_cons,List.mem_cons] at he
    rcases he with rfl | he
    · exact hab.2
    · exact ih he

theorem trace_cycle_length_le {X : Type*} {G : SimpleGraph X} {u v : X}
    (p : G.Walk u v) {a : X} (q : (traceGraph p).Walk a a) (hq : q.IsCycle) :
    q.length ≤ p.length := by
  have h := hq.isCircuit.isTrail.edges_nodup.length_le_of_subset (trace_walk_edges_subset p q)
  simpa using h

theorem short_trace_acyclic {X : Type*} {G : SimpleGraph X} (g : ℕ)
    (girth : ∀ a, ∀ q : G.Walk a a, q.IsCycle → g ≤ q.length)
    {u v : X} (p : G.Walk u v) (hp : p.length < g) : (traceGraph p).IsAcyclic := by
  intro a q hq
  have hmap := SimpleGraph.Walk.IsCycle.map (f := traceInclusion p)
    (show Function.Injective (traceInclusion p) from fun _ _ h => h) hq
  have hlow := girth a (q.map (traceInclusion p)) hmap
  have hupp := trace_cycle_length_le p q hq
  have hlow' := hlow.trans_eq (SimpleGraph.Walk.length_map (traceInclusion p) q)
  omega

/-- If a product route is shorter than `b`, its true incidence support is
acyclic whenever the cover has girth at least `2*b`. This closes the cyclic
support branch using actual lifted paths and the proved connector count. The
remaining product-distance obligation is the nested-excursion/tree branch. -/
theorem short_physical_walk_has_acyclic_incidence [Fintype F] [Fintype E]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V) (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (A b : ℕ)
    (girth : B.GirthAtLeast (2*b)) (l : Fin B.nLeft) (s t : V)
    (p : ((physicalProduct B arc harc cutEndpoint hcut inner A).deleted
      (↑(physicalCut (F := F) B F₂ A))).Walk
        (Sum.inl (Sum.inl (l,s))) (Sum.inl (Sum.inl (l,t))))
    (hp : p.length < b) :
    ∃ expanded : (expandedGraph B arc inner F₂).Walk (Sum.inl (l,s)) (Sum.inl (l,t)),
      expanded.IsPath ∧ weightedLength (physicalWeight B) expanded ≤ p.length ∧
      ∃ incidence : B.graph.Walk (Sum.inl l) (Sum.inl l),
        incidence.length = weightedLength (connectorWeight B) expanded ∧
        (traceGraph incidence).IsAcyclic := by
  obtain ⟨expanded,hpath,hweight⟩ :=
    physical_walk_to_simple_expanded B arc harc cutEndpoint hcut inner F₂ A p
  dsimp only [retractStub, representative] at expanded hpath hweight
  obtain ⟨incidence,hinc⟩ := own_pair_incidence_closed B arc inner F₂ l s t expanded
  refine ⟨expanded,hpath,hweight,incidence,hinc,?_⟩
  apply short_trace_acyclic (2*b) girth incidence
  have hcount := outer_connector_count_le_twice_physical B arc inner F₂ (l,s) (l,t) expanded hpath
  rw [hinc]
  omega

/-! ## Exact leaf-excursion geometry -/

theorem expanded_inner_adj_iff (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (r : Fin B.nRight) (x y : (Fin k × Bool) ⊕ W) :
    (expandedGraph B arc inner F₂).Adj (Sum.inr (r,x)) (Sum.inr (r,y)) ↔
      (inner.deleted F₂).Adj x y := by
  constructor
  · intro h
    rcases h with ⟨r',x',y',hx,hy,hxy⟩ | h | h
    · have hx' := Sum.inr.inj hx
      have hy' := Sum.inr.inj hy
      have hxx := (Prod.mk.inj hx').2
      have hyy := (Prod.mk.inj hy').2
      simpa [hxx,hyy] using hxy
    · rcases h with ⟨r',j,b,hx,hy⟩
      cases hx
    · rcases h with ⟨r',j,b,hx,hy⟩
      cases hx
  · intro h
    exact Or.inl ⟨r,x,y,rfl,rfl,h⟩

theorem inner_walk_of_support (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (r : Fin B.nRight) {u v : ExpandedProductVertex B V W}
    (p : (expandedGraph B arc inner F₂).Walk u v)
    (hsupport : ∀ z ∈ p.support, ∃ x, z = Sum.inr (r,x))
    (x y : (Fin k × Bool) ⊕ W) (hu : u = Sum.inr (r,x)) (hv : v = Sum.inr (r,y)) :
    ∃ q : (inner.deleted F₂).Walk x y, q.length = weightedLength (physicalWeight B) p := by
  induction p generalizing x y with
  | nil =>
    have hxy : x = y := (Prod.mk.inj (Sum.inr.inj (hu.symm.trans hv))).2
    subst y
    exact ⟨.nil,rfl⟩
  | @cons u v w huv p ih =>
    obtain ⟨z,hz⟩ := hsupport v (by simp [p.start_mem_support])
    have htail : ∀ z ∈ p.support, ∃ x, z = Sum.inr (r,x) := by
      intro z hmem
      exact hsupport z (by simp [hmem])
    obtain ⟨q,hq⟩ := ih htail z y hz hv
    have hinner : (inner.deleted F₂).Adj x z := by
      apply (expanded_inner_adj_iff B arc inner F₂ r x z).mp
      simpa only [hu,hz] using huv
    refine ⟨.cons hinner q,?_⟩
    simp [hq,hu,hz,physicalWeight,Nat.add_comm]

/-- An innermost visit entering and leaving through opposite connectors of
the same incidence really is an own-session inner walk, so the induction's
base excursion pays the original `b₂` deletion distance. -/
theorem pure_inner_excursion_lower (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (b₂ : ℕ)
    (distance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (r : Fin B.nRight) (j : Fin k)
    (p : (expandedGraph B arc inner F₂).Walk
      (Sum.inr (r,Sum.inl (j,false))) (Sum.inr (r,Sum.inl (j,true))))
    (hsupport : ∀ z ∈ p.support, ∃ x, z = Sum.inr (r,x)) :
    b₂ ≤ weightedLength (physicalWeight B) p := by
  obtain ⟨q,hq⟩ := inner_walk_of_support B arc inner F₂ r p hsupport _ _ rfl rfl
  exact (distance j q).trans_eq hq

theorem expanded_edge_weight_sum (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    {u v : ExpandedProductVertex B V W} (h : (expandedGraph B arc inner F₂).Adj u v) :
    physicalWeight B u v + connectorWeight B u v = 1 := by
  rcases h with ⟨r,x,y,rfl,rfl,hxy⟩ | h | h
  · rfl
  · rcases h with ⟨r,j,b,rfl,rfl⟩
    rfl
  · rcases h with ⟨r,j,b,rfl,rfl⟩
    rfl

theorem expanded_weight_sum (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    {u v : ExpandedProductVertex B V W} (p : (expandedGraph B arc inner F₂).Walk u v) :
    weightedLength (physicalWeight B) p + weightedLength (connectorWeight B) p = p.length := by
  induction p with
  | nil => rfl
  | cons huv p ih =>
    have he := expanded_edge_weight_sum B arc inner F₂ huv
    simp only [weightedLength_cons,SimpleGraph.Walk.length_cons]
    omega

/-- Distinct outer vertices cannot be connected for free using zero
connectors. This is derived from the actual simple path, not postulated as an
outer-excursion condition. -/
theorem distinct_outer_path_positive_cost (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (a b : Fin B.nLeft × V) (hne : a ≠ b)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl a) (Sum.inl b)) (hp : p.IsPath) :
    1 ≤ weightedLength (physicalWeight B) p := by
  have hcount := outer_connector_count_le_twice_physical B arc inner F₂ a b p hp
  have hsum := expanded_weight_sum B arc inner F₂ p
  have hpos : 0 < p.length := by
    by_contra hn
    have hzero : p.length = 0 := by omega
    have hu : (Sum.inl a : ExpandedProductVertex B V W) = Sum.inl b :=
      p.eq_of_length_eq_zero hzero
    exact hne (Sum.inl.inj hu)
  omega

/-! ## Finite first-return extraction and forest separation -/

/-- Split an actual finite walk at its first vertex satisfying a predicate.
No internal vertex of the prefix satisfies the predicate. This is the
constructive splitting operation needed for nested copy excursions. -/
theorem first_hit_split {X : Type*} {G : SimpleGraph X} (P : X → Prop)
    {u v : X} (p : G.Walk u v) (hv : P v) :
    ∃ w, ∃ first : G.Walk u w, ∃ rest : G.Walk w v,
      P w ∧ first.append rest = p ∧ ∀ z ∈ first.support.dropLast, ¬ P z := by
  classical
  induction p with
  | nil => exact ⟨_,.nil,.nil,hv,rfl,by simp⟩
  | @cons u v w huv p ih =>
    by_cases hu : P u
    · exact ⟨u,.nil,.cons huv p,hu,rfl,by simp⟩
    · obtain ⟨z,first,rest,hz,heq,hfirst⟩ := ih hv
      refine ⟨z,.cons huv first,rest,hz,?_,?_⟩
      · rw [SimpleGraph.Walk.cons_append,heq]
      · intro x hx
        rw [SimpleGraph.Walk.support_cons,List.dropLast_cons_of_ne_nil first.support_ne_nil] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact hfirst x hx

/-- Two distinct neighbors of a vertex in a forest cannot be joined while
avoiding that vertex. This proves the same-incidence return rule rather than
assuming a matching of entrance and exit ports. -/
theorem acyclic_neighbors_equal {X : Type*} {G : SimpleGraph X}
    (hG : G.IsAcyclic) {root a b : X} (ha : G.Adj root a) (hb : G.Adj root b)
    (p : G.Walk a b) (havoid : root ∉ p.support) : a = b := by
  classical
  by_contra hne
  let via : G.Walk a b := .cons ha.symm (.cons hb .nil)
  have hvia : via.IsPath := by
    simp [via, SimpleGraph.Walk.cons_isPath_iff, hne, ha.ne.symm, hb.ne]
  have heq := congrArg Subtype.val
    ((hG.subsingleton_path a b).elim ⟨p.bypass,p.bypass_isPath⟩ ⟨via,hvia⟩)
  change p.bypass = via at heq
  have hmem : root ∈ p.bypass.support := by rw [heq]; simp [via]
  exact havoid (p.support_bypass_subset_support hmem)

def SupportedMap {X Y : Type*} {G : SimpleGraph X} (f : X → Y) (H : SimpleGraph Y)
    {u v : X} (p : G.Walk u v) : Prop :=
  ∀ dart ∈ p.darts, f dart.fst = f dart.snd ∨ H.Adj (f dart.fst) (f dart.snd)

@[simp] theorem supportedMap_append_iff {X Y : Type*} {G : SimpleGraph X}
    (f : X → Y) (H : SimpleGraph Y) {u v w : X}
    (p : G.Walk u v) (q : G.Walk v w) :
    SupportedMap f H (p.append q) ↔ SupportedMap f H p ∧ SupportedMap f H q := by
  simp only [SupportedMap,SimpleGraph.Walk.darts_append,List.mem_append]
  aesop

theorem supportedMap_of_cons {X Y : Type*} {G : SimpleGraph X}
    (f : X → Y) (H : SimpleGraph Y) {u v w : X}
    (h : G.Adj u v) (p : G.Walk v w) (hm : SupportedMap f H (.cons h p)) :
    SupportedMap f H p := by
  intro dart hd
  exact hm dart (by simp [hd])

@[simp] theorem weightedLength_concat {X : Type*} {G : SimpleGraph X}
    (weight : X → X → ℕ) {u v w : X} (p : G.Walk u v) (h : G.Adj v w) :
    weightedLength weight (p.concat h) = weightedLength weight p + weight v w := by
  rw [SimpleGraph.Walk.concat_eq_append,weightedLength_append]
  simp

/-- Exact incidence projection, strengthened to show that every actual
crossing of the expanded walk belongs to the returned incidence trace. -/
theorem exact_stuttering_trace_map {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : X → Y) (weight : X → X → ℕ)
    (edge_map : ∀ {u v}, G.Adj u v →
      (f u = f v ∧ weight u v = 0) ∨ (H.Adj (f u) (f v) ∧ weight u v = 1))
    {u v : X} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v),
      q.length = weightedLength weight p ∧ SupportedMap f (traceGraph q) p := by
  induction p with
  | nil => exact ⟨.nil,rfl,by simp [SupportedMap]⟩
  | @cons u v w huv p ih =>
    obtain ⟨q,hq,hm⟩ := ih
    rcases edge_map huv with ⟨heq,hw⟩ | ⟨hadj,hw⟩
    · rw [heq]
      refine ⟨q,by simp [hw,hq],?_⟩
      intro dart hd
      simp only [SimpleGraph.Walk.darts_cons,List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Or.inl heq
      · exact hm dart hd
    · refine ⟨.cons hadj q,by simp [hw,hq,Nat.add_comm],?_⟩
      intro dart hd
      simp only [SimpleGraph.Walk.darts_cons,List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Or.inr ⟨hadj,by simp⟩
      · rcases hm dart hd with heq | hcross
        · exact Or.inl heq
        · exact Or.inr ⟨hcross.1,by simp [hcross.2]⟩

theorem short_physical_walk_tree_support [Fintype F] [Fintype E]
    (arc : Fin d → Bool → V) (harc : ∀ c, arc c false ≠ arc c true)
    (cutEndpoint : F → Bool → V) (hcut : ∀ f, cutEndpoint f false ≠ cutEndpoint f true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (A b : ℕ)
    (girth : B.GirthAtLeast (2*b)) (l : Fin B.nLeft) (s t : V)
    (p : ((physicalProduct B arc harc cutEndpoint hcut inner A).deleted
      (↑(physicalCut (F := F) B F₂ A))).Walk
        (Sum.inl (Sum.inl (l,s))) (Sum.inl (Sum.inl (l,t))))
    (hp : p.length < b) :
    ∃ expanded : (expandedGraph B arc inner F₂).Walk (Sum.inl (l,s)) (Sum.inl (l,t)),
      expanded.IsPath ∧ weightedLength (physicalWeight B) expanded ≤ p.length ∧
      ∃ T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight),
        T.IsAcyclic ∧ SupportedMap (incidenceVertex B) T expanded := by
  obtain ⟨expanded,hpath,hweight⟩ :=
    physical_walk_to_simple_expanded B arc harc cutEndpoint hcut inner F₂ A p
  dsimp only [retractStub,representative] at expanded hpath hweight
  obtain ⟨incidence,hinc,hm⟩ := exact_stuttering_trace_map (incidenceVertex B)
    (connectorWeight B) (expanded_incidence_step B arc inner F₂) expanded
  refine ⟨expanded,hpath,hweight,traceGraph incidence,?_,hm⟩
  apply short_trace_acyclic (2*b) girth incidence
  have hcount := outer_connector_count_le_twice_physical B arc inner F₂ (l,s) (l,t) expanded hpath
  rw [hinc]
  omega

/-- Stuttering projection restricted to the darts actually used by a walk.
Every projected vertex comes from that walk's support, which is essential for
first-return and forbidden-copy arguments. -/
theorem supported_walk_map {X Y : Type*} {G : SimpleGraph X}
    (f : X → Y) (H : SimpleGraph Y) {u v : X} (p : G.Walk u v)
    (hm : SupportedMap f H p) :
    ∃ q : H.Walk (f u) (f v), ∀ y ∈ q.support, ∃ x ∈ p.support, f x = y := by
  induction p with
  | nil =>
    refine ⟨.nil,?_⟩
    intro y hy
    simp only [SimpleGraph.Walk.support_nil,List.mem_singleton] at hy
    exact ⟨_,by simp,hy.symm⟩
  | @cons u v w huv p ih =>
    have htail : SupportedMap f H p := by
      intro dart hd
      exact hm dart (by simp [hd])
    obtain ⟨q,hq⟩ := ih htail
    have hhead := hm { fst := u, snd := v, adj := huv } (by simp)
    rcases hhead with heq | hadj
    · change f u = f v at heq
      rw [heq]
      refine ⟨q,?_⟩
      intro y hy
      obtain ⟨x,hx,hxy⟩ := hq y hy
      exact ⟨x,by simp [hx],hxy⟩
    · refine ⟨.cons hadj q,?_⟩
      intro y hy
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨u,by simp,rfl⟩
      · obtain ⟨x,hx,hxy⟩ := hq y hy
        exact ⟨x,by simp [hx],hxy⟩

/-- In a forest-supported excursion, entering and returning to the same outer
copy forces the same adjacent inner copy, even if the interior walk is long
and visits other copies. This is the formal first-return matching rule. -/
theorem outer_excursion_same_inner (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) (r r' : Fin B.nRight)
    (x y : (Fin k × Bool) ⊕ W)
    (enter : T.Adj (Sum.inl l) (Sum.inr r))
    (leave : T.Adj (Sum.inl l) (Sum.inr r'))
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inr (r,x)) (Sum.inr (r',y)))
    (hm : SupportedMap (incidenceVertex B) T p)
    (havoid : ∀ z ∈ p.support, incidenceVertex B z ≠ Sum.inl l) : r = r' := by
  obtain ⟨q,hq⟩ := supported_walk_map (incidenceVertex B) T p hm
  have hno : Sum.inl l ∉ q.support := by
    intro hmem
    obtain ⟨z,hz,heq⟩ := hq _ hmem
    exact havoid z hz heq
  have heq := acyclic_neighbors_equal hT enter leave q hno
  exact Sum.inr.inj heq

/-- Once the forest forces the same neighboring inner copy, the cover's
session colors force the same incidence/session. Opposite endpoints therefore
project to a genuine named outer arc, not an arbitrary pair of outer nodes. -/
theorem matching_connectors_give_arc (arc : Fin d → Bool → V)
    (l : Fin B.nLeft) (r : Fin B.nRight) (s t : V) (hst : s ≠ t)
    (x y : (Fin k × Bool) ⊕ W)
    (enter : connector B arc (Sum.inl (l,s)) (Sum.inr (r,x)))
    (leave : connector B arc (Sum.inl (l,t)) (Sum.inr (r,y))) :
    ∃ j b, x = Sum.inl (j,b) ∧ y = Sum.inl (j,!b) ∧
      s = arc (B.rightType r) b ∧ t = arc (B.rightType r) (!b) := by
  rcases enter with ⟨ri,j,b,hs,hx⟩
  rcases leave with ⟨ri',j',b',ht,hy⟩
  have hx' := Prod.mk.inj (Sum.inr.inj hx)
  have hy' := Prod.mk.inj (Sum.inr.inj hy)
  rcases hx' with ⟨rfl,rfl⟩
  rcases hy' with ⟨hr,rfl⟩
  subst ri'
  have hs' := Prod.mk.inj (Sum.inl.inj hs)
  have ht' := Prod.mk.inj (Sum.inl.inj ht)
  have hj : j = j' := B.different_sessions_different_left r (hs'.1.symm.trans ht'.1)
  subst j'
  have hb : b ≠ b' := by
    intro h
    apply hst
    exact hs'.2.trans ((congrArg (arc (B.rightType r)) h).trans ht'.2.symm)
  have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
  subst b'
  exact ⟨j,b,rfl,rfl,hs'.2,ht'.2⟩

/-- A first hit exists as soon as the predicate holds anywhere on the walk;
the destination itself need not satisfy it. -/
theorem first_hit_mem_split {X : Type*} {G : SimpleGraph X} (P : X → Prop)
    {u v : X} (p : G.Walk u v) (hex : ∃ z ∈ p.support, P z) :
    ∃ w, ∃ first : G.Walk u w, ∃ rest : G.Walk w v,
      P w ∧ first.append rest = p ∧ ∀ z ∈ first.support.dropLast, ¬ P z := by
  classical
  obtain ⟨z,hz,hPz⟩ := hex
  obtain ⟨w,first,middle,hw,heq,hfirst⟩ := first_hit_split P (p.takeUntil z hz) hPz
  refine ⟨w,first,middle.append (p.dropUntil z hz),hw,?_,hfirst⟩
  rw [SimpleGraph.Walk.append_assoc,heq,p.take_spec hz]

/-- A literal subwalk decomposition of one departure from and first return
to a copy. The middle avoids that copy throughout. No distance statement is
part of this data. -/
structure CopyExcursion {X Y : Type*} {G : SimpleGraph X}
    (f : X → Y) (root : Y) {u v : X} (p : G.Walk u v) where
  a : X
  b : X
  c : X
  d : X
  before : G.Walk u a
  enter : G.Adj a b
  middle : G.Walk b c
  leave : G.Adj c d
  after : G.Walk d v
  decomposition : before.append ((SimpleGraph.Walk.cons enter (middle.concat leave)).append after) = p
  a_root : f a = root
  d_root : f d = root
  avoids : ∀ z ∈ middle.support, f z ≠ root

theorem copy_excursion_exists {X Y : Type*} {G : SimpleGraph X}
    (f : X → Y) (root : Y) {u v : X} (p : G.Walk u v)
    (hu : f u = root) (hv : f v = root)
    (hout : ∃ z ∈ p.support, f z ≠ root) : Nonempty (CopyExcursion f root p) := by
  classical
  obtain ⟨b,first,rest,hb,hfirst,hinside⟩ :=
    first_hit_mem_split (fun z => f z ≠ root) p hout
  have hfirst_nonempty : ¬ first.Nil := by
    intro hnil
    apply hb
    rw [← hnil.eq]
    exact hu
  obtain ⟨d,back,last,hd,hback,havoids⟩ :=
    first_hit_split (fun z => f z = root) rest hv
  have hback_nonempty : ¬ back.Nil := by
    intro hnil
    exact hb (hnil.eq ▸ hd)
  refine ⟨{
    a := first.penultimate
    b := b
    c := back.penultimate
    d := d
    before := first.dropLast
    enter := first.adj_penultimate hfirst_nonempty
    middle := back.dropLast
    leave := back.adj_penultimate hback_nonempty
    after := last
    decomposition := ?_
    a_root := ?_
    d_root := hd
    avoids := ?_ }⟩
  · rw [SimpleGraph.Walk.cons_append,← SimpleGraph.Walk.concat_append,
      SimpleGraph.Walk.concat_dropLast,SimpleGraph.Walk.concat_dropLast,hback,hfirst]
  · exact not_not.mp (hinside _ (first.penultimate_mem_dropLast_support hfirst_nonempty))
  · intro z hz
    rw [SimpleGraph.Walk.support_dropLast hback_nonempty] at hz
    exact havoids z hz

namespace CopyExcursion

variable {X Y : Type*} {G : SimpleGraph X} {f : X → Y} {root : Y}
  {u v : X} {p : G.Walk u v} (e : CopyExcursion f root p)

theorem whole_isPath (hp : p.IsPath) : (SimpleGraph.Walk.cons e.enter (e.middle.concat e.leave)).IsPath := by
  have hp' := (congrArg (fun q => q.IsPath) e.decomposition).mpr hp
  exact hp'.of_append_right.of_append_left

theorem middle_isPath (hp : p.IsPath) : e.middle.IsPath := by
  have h := (e.whole_isPath hp).of_cons
  rw [SimpleGraph.Walk.concat_eq_append] at h
  exact h.of_append_left

theorem outer_ne (hp : p.IsPath) : e.a ≠ e.d := by
  intro heq
  have hnil := (e.whole_isPath hp).nil_iff_eq.mpr heq
  exact SimpleGraph.Walk.not_nil_cons hnil

theorem middle_length_lt : e.middle.length < p.length := by
  have h := congrArg SimpleGraph.Walk.length e.decomposition
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_concat] at h
  omega

theorem middle_weight_le (weight : X → X → ℕ) :
    weightedLength weight e.middle ≤ weightedLength weight p := by
  have hw := congrArg (weightedLength weight) e.decomposition
  simp only [weightedLength_append,weightedLength_cons,weightedLength_concat] at hw
  omega

theorem middle_supported (T : SimpleGraph Y) (hm : SupportedMap f T p) :
    SupportedMap f T e.middle := by
  have hm' := (congrArg (SupportedMap f T) e.decomposition).mpr hm
  rw [supportedMap_append_iff,supportedMap_append_iff] at hm'
  have h := supportedMap_of_cons f T e.enter _ hm'.2.1
  rw [SimpleGraph.Walk.concat_eq_append,supportedMap_append_iff] at h
  exact h.1

theorem enter_supported (T : SimpleGraph Y) (hm : SupportedMap f T p) :
    T.Adj root (f e.b) := by
  have hm' := (congrArg (SupportedMap f T) e.decomposition).mpr hm
  rw [supportedMap_append_iff,supportedMap_append_iff] at hm'
  have h := hm'.2.1 { fst := e.a, snd := e.b, adj := e.enter } (by simp)
  rcases h with heq | hcross
  · exact False.elim (e.avoids e.b e.middle.start_mem_support (heq.symm.trans e.a_root))
  · simpa only [e.a_root] using hcross

theorem leave_supported (T : SimpleGraph Y) (hm : SupportedMap f T p) :
    T.Adj root (f e.c) := by
  have hm' := (congrArg (SupportedMap f T) e.decomposition).mpr hm
  rw [supportedMap_append_iff,supportedMap_append_iff] at hm'
  have htail := supportedMap_of_cons f T e.enter _ hm'.2.1
  rw [SimpleGraph.Walk.concat_eq_append,supportedMap_append_iff] at htail
  have h := htail.2 { fst := e.c, snd := e.d, adj := e.leave } (by simp)
  rcases h with heq | hcross
  · exact False.elim (e.avoids e.c e.middle.end_mem_support (heq.trans e.d_root))
  · simpa only [e.d_root] using hcross.symm

theorem middle_same_copy (T : SimpleGraph Y) (hT : T.IsAcyclic)
    (hm : SupportedMap f T p) : f e.b = f e.c := by
  obtain ⟨q,hq⟩ := supported_walk_map f T e.middle (e.middle_supported T hm)
  apply acyclic_neighbors_equal hT (e.enter_supported T hm) (e.leave_supported T hm) q
  intro hr
  obtain ⟨z,hz,hzr⟩ := hq root hr
  exact e.avoids z hz hzr

end CopyExcursion

theorem vertex_of_outer_copy (l : Fin B.nLeft) (u : ExpandedProductVertex B V W)
    (hu : incidenceVertex B u = Sum.inl l) : ∃ x, u = Sum.inl (l,x) := by
  rcases u with ⟨l',x⟩ | rx
  · have h : l' = l := Sum.inl.inj hu
    subst l'
    exact ⟨x,rfl⟩
  · cases hu

theorem vertex_of_inner_copy (r : Fin B.nRight) (u : ExpandedProductVertex B V W)
    (hu : incidenceVertex B u = Sum.inr r) : ∃ x, u = Sum.inr (r,x) := by
  rcases u with lv | ⟨r',x⟩
  · cases hu
  · have h : r' = r := Sum.inr.inj hu
    subst r'
    exact ⟨x,rfl⟩

theorem connector_collapse_eq (arc : Fin d → Bool → V)
    {u v : ExpandedProductVertex B V W} (h : connector B arc u v) :
    collapseVertex B arc u = collapseVertex B arc v := by
  rcases h with ⟨r,j,b,rfl,rfl⟩
  rfl

theorem same_inner_unique_at_outer (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true) (lv : Fin B.nLeft × V)
    (r : Fin B.nRight) (x y : (Fin k × Bool) ⊕ W)
    (h : connector B arc (Sum.inl lv) (Sum.inr (r,x)))
    (h' : connector B arc (Sum.inl lv) (Sum.inr (r,y))) : x = y := by
  apply innerEmbedding_injective B arc harc r
  exact (connector_collapse_eq B arc h).symm.trans (connector_collapse_eq B arc h')

theorem outer_distinct_has_outside (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (l : Fin B.nLeft) (s t : V) (hst : s ≠ t)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl (l,s)) (Sum.inl (l,t))) :
    ∃ z ∈ p.support, incidenceVertex B z ≠ Sum.inl l := by
  cases p with
  | nil => exact False.elim (hst rfl)
  | @cons _ v _ huv p =>
    cases v with
    | inl lv => exact False.elim (no_outer_outer_edge B arc inner F₂ (l,s) lv huv)
    | inr rx => exact ⟨Sum.inr rx,by simp [p.start_mem_support],by simp [incidenceVertex]⟩

/-- Extract a strictly shorter actual own-session inner excursion from a
simple outer-copy path whose incidence support is a forest. The extracted
walk may still have nested excursions, which are handled by induction later. -/
theorem outer_extract_inner (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) (s t : V) (hst : s ≠ t)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl (l,s)) (Sum.inl (l,t)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p) :
    ∃ r j b, ∃ q : (expandedGraph B arc inner F₂).Walk
      (Sum.inr (r,Sum.inl (j,b))) (Sum.inr (r,Sum.inl (j,!b))),
      q.IsPath ∧ SupportedMap (incidenceVertex B) T q ∧ q.length < p.length ∧
      weightedLength (physicalWeight B) q ≤ weightedLength (physicalWeight B) p := by
  obtain ⟨e⟩ := copy_excursion_exists (incidenceVertex B) (Sum.inl l) p rfl rfl
    (outer_distinct_has_outside B arc inner F₂ l s t hst p)
  have hp' := e.middle_isPath hp
  have hm' := e.middle_supported T hm
  have hlen := e.middle_length_lt
  have hcost := e.middle_weight_le (physicalWeight B)
  have hsame := e.middle_same_copy T hT hm
  have hne := e.outer_ne hp
  rcases e with ⟨a,b,c,d,before,enter,middle,leave,after,hdec,ha,hd,hav⟩
  dsimp only at hp' hm' hlen hcost hsame hne
  obtain ⟨s',rfl⟩ := vertex_of_outer_copy B l a ha
  obtain ⟨t',rfl⟩ := vertex_of_outer_copy B l d hd
  have hst' : s' ≠ t' := by intro h; apply hne; simp [h]
  cases b with
  | inl lv => exact False.elim (no_outer_outer_edge B arc inner F₂ (l,s') lv enter)
  | inr rx =>
    rcases rx with ⟨r,x⟩
    obtain ⟨y,rfl⟩ := vertex_of_inner_copy B r c hsame.symm
    obtain ⟨j,bit,hx,hy,_,_⟩ := matching_connectors_give_arc B arc l r s' t' hst' x y
      (outer_inner_adj_connector B arc inner F₂ _ _ enter)
      (outer_inner_adj_connector B arc inner F₂ _ _ leave.symm)
    subst x
    subst y
    exact ⟨r,j,bit,middle,hp',hm',hlen,hcost⟩

theorem inner_adj_same_copy (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (r r' : Fin B.nRight) (x y : (Fin k × Bool) ⊕ W)
    (h : (expandedGraph B arc inner F₂).Adj (Sum.inr (r,x)) (Sum.inr (r',y))) : r = r' := by
  rcases h with ⟨r₀,x₀,y₀,hx,hy,hxy⟩ | h | h
  · exact (Prod.mk.inj (Sum.inr.inj hx)).1.trans ((Prod.mk.inj (Sum.inr.inj hy)).1.symm)
  · rcases h with ⟨ri,j,b,hx,hy⟩
    cases hx
  · rcases h with ⟨ri,j,b,hx,hy⟩
    cases hx

/-- A nested visit leaving an inner copy contains an actual strictly shorter
outer-copy path between distinct vertices. The distinctness follows from the
proved injectivity of the inner-copy embedding, not an excursion assumption. -/
theorem inner_extract_outer (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (r : Fin B.nRight) (x y : (Fin k × Bool) ⊕ W)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inr (r,x)) (Sum.inr (r,y)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p)
    (hout : ∃ z ∈ p.support, incidenceVertex B z ≠ Sum.inr r) :
    ∃ l s t, s ≠ t ∧ ∃ q : (expandedGraph B arc inner F₂).Walk
      (Sum.inl (l,s)) (Sum.inl (l,t)),
      q.IsPath ∧ SupportedMap (incidenceVertex B) T q ∧ q.length < p.length ∧
      weightedLength (physicalWeight B) q ≤ weightedLength (physicalWeight B) p := by
  obtain ⟨e⟩ := copy_excursion_exists (incidenceVertex B) (Sum.inr r) p rfl rfl hout
  have hp' := e.middle_isPath hp
  have hm' := e.middle_supported T hm
  have hlen := e.middle_length_lt
  have hcost := e.middle_weight_le (physicalWeight B)
  have hsame := e.middle_same_copy T hT hm
  have hne := e.outer_ne hp
  have hstart := e.avoids e.b e.middle.start_mem_support
  rcases e with ⟨a,b,c,d,before,enter,middle,leave,after,hdec,ha,hd,hav⟩
  dsimp only at hp' hm' hlen hcost hsame hne hstart
  obtain ⟨x',rfl⟩ := vertex_of_inner_copy B r a ha
  obtain ⟨y',rfl⟩ := vertex_of_inner_copy B r d hd
  cases b with
  | inr rx =>
    rcases rx with ⟨r',z⟩
    have hr := inner_adj_same_copy B arc inner F₂ r r' x' z enter
    exact False.elim (hstart (by simp [incidenceVertex,hr]))
  | inl lv =>
    rcases lv with ⟨l,s⟩
    obtain ⟨t,rfl⟩ := vertex_of_outer_copy B l c hsame.symm
    have hst : s ≠ t := by
      intro hst
      subst t
      have heq := same_inner_unique_at_outer B arc harc (l,s) r x' y'
        (outer_inner_adj_connector B arc inner F₂ _ _ enter.symm)
        (outer_inner_adj_connector B arc inner F₂ _ _ leave)
      apply hne
      simp [heq]
    exact ⟨l,s,t,hst,middle,hp',hm',hlen,hcost⟩

theorem pure_inner_excursion_lower_either (arc : Fin d → Bool → V)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (b₂ : ℕ)
    (distance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (r : Fin B.nRight) (j : Fin k) (bit : Bool)
    (p : (expandedGraph B arc inner F₂).Walk
      (Sum.inr (r,Sum.inl (j,bit))) (Sum.inr (r,Sum.inl (j,!bit))))
    (hsupport : ∀ z ∈ p.support, ∃ x, z = Sum.inr (r,x)) :
    b₂ ≤ weightedLength (physicalWeight B) p := by
  obtain ⟨q,hq⟩ := inner_walk_of_support B arc inner F₂ r p hsupport _ _ rfl rfl
  cases bit with
  | false => exact (distance j q).trans_eq hq
  | true =>
    have h := distance j q.reverse
    have hlen := q.length_reverse
    omega

/-- The complete nested-excursion induction: every forest-supported simple
path joining distinct outer vertices in one copy costs at least b₂. The proof
extracts actual subwalks, descends strictly in their finite length, and ends in
an original inner own-pair walk. No excursion cost is assumed. -/
theorem forest_outer_path_lower (arc : Fin d → Bool → V)
    (harc : ∀ c, arc c false ≠ arc c true)
    (inner : EdgeGraph ((Fin k × Bool) ⊕ W) E) (F₂ : Set E) (b₂ : ℕ)
    (distance : inner.OwnPairDistanceAtLeast F₂
      (fun j => Sum.inl (j,false)) (fun j => Sum.inl (j,true)) b₂)
    (T : SimpleGraph (Fin B.nLeft ⊕ Fin B.nRight)) (hT : T.IsAcyclic)
    (l : Fin B.nLeft) (s t : V) (hst : s ≠ t)
    (p : (expandedGraph B arc inner F₂).Walk (Sum.inl (l,s)) (Sum.inl (l,t)))
    (hp : p.IsPath) (hm : SupportedMap (incidenceVertex B) T p) :
    b₂ ≤ weightedLength (physicalWeight B) p := by
  classical
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing l s t p with
  | h n ih =>
    obtain ⟨r,j,bit,q,hq,hqm,hqlen,hqcost⟩ :=
      outer_extract_inner B arc inner F₂ T hT l s t hst p hp hm
    by_cases hall : ∀ z ∈ q.support, incidenceVertex B z = Sum.inr r
    · have hsupp : ∀ z ∈ q.support, ∃ x, z = Sum.inr (r,x) := by
        intro z hz
        exact vertex_of_inner_copy B r z (hall z hz)
      exact (pure_inner_excursion_lower_either B arc inner F₂ b₂ distance r j bit q hsupp).trans hqcost
    · have hout : ∃ z ∈ q.support, incidenceVertex B z ≠ Sum.inr r := by
        push Not at hall
        exact hall
      obtain ⟨l',s',t',hst',child,hchild,hchildm,hchildlen,hchildcost⟩ :=
        inner_extract_outer B arc harc inner F₂ T hT r _ _ q hq hqm hout
      have hsmall : child.length < n := by omega
      have hlow := ih child.length hsmall l' s' t' hst' child hchild hchildm rfl
      exact hlow.trans (hchildcost.trans hqcost)

#print axioms physical_walk_to_core
#print axioms physical_walk_to_simple_expanded
#print axioms own_pair_incidence_closed
#print axioms outer_connector_count_le_twice_physical
#print axioms short_physical_walk_has_acyclic_incidence
#print axioms pure_inner_excursion_lower
#print axioms first_hit_split
#print axioms acyclic_neighbors_equal
#print axioms outer_excursion_same_inner
#print axioms matching_connectors_give_arc
#print axioms copy_excursion_exists
#print axioms outer_extract_inner
#print axioms inner_extract_outer
#print axioms forest_outer_path_lower

end LiLi.InputFamilyDistance
