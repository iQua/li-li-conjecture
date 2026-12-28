import SubcubicRouting

/-! The adjacency lists at a vertex are checked against the physical edge
list. In particular, the degrees below count distinct neighbors. -/

namespace Subcubic.Net

def neighbors (g : Net) (v : Nat) := (g.node v).inputs ++ (g.node v).outputs

structure Shape (g : Net) : Prop where
  terminals_distinct : g.terminals.Nodup
  terminals_valid : ∀ v ∈ g.terminals, v < g.size
  connected : ∀ v < g.size, g.Reach v
  simple : g.physical.Nodup
  valid : ∀ u v, (u,v) ∈ g.wires → u < g.size ∧ v < g.size ∧ u ≠ v
  incident : ∀ v < g.size, ∀ u, u ∈ g.neighbors v ↔ (u,v) ∈ g.wires ∨ (v,u) ∈ g.wires
  distinct : ∀ v < g.size, (g.neighbors v).Nodup
  degree : ∀ v < g.size, (g.neighbors v).length = if v ∈ g.terminals then 1 else 3

theorem shape {g : Net} (ok : g.geometry = true) : g.Shape := by
  have geom := ok
  simp only [geometry, Bool.and_eq_true, List.all_eq_true, vertices, List.mem_range,
    decide_eq_true_eq, vertexOK, beq_iff_eq, List.contains_iff] at geom
  have distinct (v : Nat) (hv : v < g.size) : (g.neighbors v).Nodup :=
    (geom.2 v hv).1.1.1.1.1.1
  have edge (u v : Nat) (he : (u,v) ∈ g.wires) :
      u < g.size ∧ v < g.size ∧ v ∈ (g.node u).outputs ∧ g.height u < g.height v := by
    rw [mem_wires] at he
    simp only [incoming, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff] at he
    have hi := (geom.2 v he.1).1.1.2 u he.2
    exact ⟨hi.1.1, he.1, hi.1.2, hi.2⟩
  have nodup : g.wires.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro v hv
      have inp := (distinct v (List.mem_range.mp hv)).sublist (List.sublist_append_left _ _)
      exact List.Pairwise.map _ (fun a b h he => h (congrArg Prod.fst he)) inp
    · apply List.Pairwise.imp _ List.nodup_range
      intro u v h x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun he => h (congrArg Prod.snd he)
  refine ⟨geom.1.1, geom.1.2, connected ok, ?_, ?_, ?_, distinct, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nodup
    rintro ⟨u,v⟩ ⟨x,y⟩ he hf h hk
    have hu := (edge u v he).2.2.2
    have hx := (edge x y hf).2.2.2
    simp only [key, Prod.mk.injEq] at hk
    have same : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by omega
    rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h rfl
    · omega
  · intro u v he
    have hb := edge u v he
    refine ⟨hb.1,hb.2.1,?_⟩
    rintro rfl
    exact (Nat.lt_irrefl _) hb.2.2.2
  · intro v hv u
    rw [neighbors, List.mem_append]
    constructor
    · rintro (hin | hout)
      · exact Or.inl ((mem_wires ..).mpr (by simp [incoming, hv, hin]))
      · exact Or.inr ((mem_wires ..).mpr ((geom.2 v hv).1.2 u hout))
    · rintro (hin | hout)
      · left
        simpa [mem_wires, incoming, hv] using hin
      · exact Or.inr (edge v u hout).2.2.1
  · intro v hv
    exact (geom.2 v hv).1.1.1.1.1.2

end Subcubic.Net
