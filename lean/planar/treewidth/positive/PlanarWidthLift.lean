import PlanarWidth

namespace PlanarV2

variable {n k : Nat}

private def liftedBag {G : Graph n} (T : Decomposition G)
    (neighbors : Nat → List (Fin n)) (i : Nat) : List (Fin (n + k)) :=
  if i < T.m then (T.bag i).map (Fin.castAdd k)
  else if h : i - T.m < k then
    Fin.natAdd n (⟨i - T.m, h⟩ : Fin k) :: (neighbors (i - T.m)).map (Fin.castAdd k)
  else []

private def liftedParent {G : Graph n} (T : Decomposition G)
    (anchor : Nat → Nat) (i : Nat) : Nat :=
  if i < T.m then T.parent i else anchor (i - T.m)

private def liftedTop {G : Graph n} (T : Decomposition G) (v : Fin (n + k)) : Nat :=
  if h : v.val < n then T.top (v.castLT h) else T.m + (v.val - n)

private theorem old_bag {G : Graph n} (T : Decomposition G) (neighbors)
    {i : Nat} (h : i < T.m) :
    liftedBag (k := k) T neighbors i = (T.bag i).map (Fin.castAdd k) := by
  simp [liftedBag, h]

private theorem new_bag {G : Graph n} (T : Decomposition G) (neighbors)
    (j : Fin k) : liftedBag T neighbors (T.m + j.val) =
      Fin.natAdd n j :: (neighbors j.val).map (Fin.castAdd k) := by
  have h : ¬ T.m + j.val < T.m := by omega
  simp [liftedBag, h, j.isLt]

private theorem old_mem {G : Graph n} (T : Decomposition G) (neighbors)
    {i : Nat} (hi : i < T.m) {v : Fin n} (hv : v ∈ T.bag i) :
    Fin.castAdd k v ∈ liftedBag T neighbors i := by
  rw [old_bag _ _ hi]
  exact List.mem_map.mpr ⟨v, hv, rfl⟩

private theorem new_mem {G : Graph n} (T : Decomposition G) (neighbors)
    (j : Fin k) : Fin.natAdd n j ∈ liftedBag T neighbors (T.m + j.val) := by
  rw [new_bag]
  exact List.mem_cons_self

private theorem attach_mem {G : Graph n} (T : Decomposition G) (neighbors)
    (j : Fin k) (v : Fin n) (hv : v ∈ neighbors j.val) :
    Fin.castAdd k v ∈ liftedBag T neighbors (T.m + j.val) := by
  rw [new_bag]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩)

private theorem old_top {G : Graph n} (T : Decomposition G) (v : Fin n) :
    liftedTop T (Fin.castAdd k v) = T.top v := by
  simp [liftedTop, v.isLt]

private theorem new_top {G : Graph n} (T : Decomposition G) (j : Fin k) :
    liftedTop T (Fin.natAdd n j) = T.m + j.val := by
  have h : ¬ (Fin.natAdd n j).val < n := by simp only [Fin.val_natAdd]; omega
  unfold liftedTop
  rw [dite_eq_right h]
  simp

private theorem split_vertex (v : Fin (n + k)) :
    (∃ a : Fin n, v = Fin.castAdd k a) ∨ (∃ j : Fin k, v = Fin.natAdd n j) := by
  by_cases h : v.val < n
  · exact Or.inl ⟨v.castLT h, Fin.ext rfl⟩
  · have hv := v.isLt
    refine Or.inr ⟨⟨v.val-n, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

/-- Edges allowed after attachment: retained old edges, and edges joining an
    added slot to one of its listed original neighbors. -/
def LiftEdge (G : Graph n) (neighbor : Nat → List (Fin n))
    (u v : Fin (n + k)) : Prop :=
  (∃ a b : Fin n, u = Fin.castAdd k a ∧ v = Fin.castAdd k b ∧ G a b = true) ∨
  (∃ (j : Fin k) (a : Fin n), a ∈ neighbor j.val ∧
    ((u = Fin.castAdd k a ∧ v = Fin.natAdd n j) ∨
     (u = Fin.natAdd n j ∧ v = Fin.castAdd k a)))

/-- Adding any number of vertices whose at-most-two original neighbors all
    lie in one old bag does not raise the width above max(old width, 2).
    In particular this covers subdivision paths of length two, any number of
    parallel subdivision slots, and fresh terminal leaves. Removing any
    original edge is allowed through the edge hypothesis. -/
theorem attach_width {G : Graph n} {H : Graph (n + k)} (T : Decomposition G) (w : Nat)
    (neighbors : Nat → List (Fin n)) (anchor : Nat → Nat)
    (baseWidth : ∀ i < T.m, (T.bag i).length ≤ w + 1)
    (widthAtLeastTwo : 2 ≤ w)
    (anchorValid : ∀ j < k, anchor j < T.m)
    (atAnchor : ∀ j < k, ∀ v ∈ neighbors j, v ∈ T.bag (anchor j))
    (short : ∀ j < k, (neighbors j).length ≤ 2)
    (edgeAllowed : ∀ u v, H u v = true → LiftEdge G neighbors u v) : WidthLE H w := by
  let bag : Nat → List (Fin (n + k)) := liftedBag T neighbors
  let par : Nat → Nat := liftedParent T anchor
  let top : Fin (n + k) → Nat := liftedTop T
  have atOld {i : Nat} (hi : i < T.m) : par i = T.parent i := by simp [par, liftedParent, hi]
  have atNew (j : Fin k) : par (T.m + j.val) = anchor j.val := by
    have h : ¬ T.m + j.val < T.m := by omega
    simp [par, liftedParent, h]
  have splitBag {i : Nat} (hi : i < T.m + k) :
      i < T.m ∨ ∃ j : Fin k, i = T.m + j.val := by
    by_cases h : i < T.m
    · exact Or.inl h
    · exact Or.inr ⟨⟨i - T.m, by omega⟩, by simp; omega⟩
  have inv {i : Nat} (hi : i < T.m + k) {v : Fin (n + k)} (hv : v ∈ bag i) :
      (∃ a : Fin n, v = Fin.castAdd k a ∧ i < T.m ∧ a ∈ T.bag i) ∨
      (∃ j : Fin k, i = T.m + j.val ∧ (v = Fin.natAdd n j ∨
        ∃ a : Fin n, v = Fin.castAdd k a ∧ a ∈ neighbors j.val)) := by
    rcases splitBag hi with ho | ⟨j,e⟩
    · have hv' : v ∈ (T.bag i).map (Fin.castAdd k) := by
        simpa [bag, old_bag T neighbors ho] using hv
      rcases List.mem_map.mp hv' with ⟨a,ha,hv⟩
      exact Or.inl ⟨a,hv.symm,ho,ha⟩
    · subst i
      have hv' : v ∈ Fin.natAdd n j :: (neighbors j.val).map (Fin.castAdd k) := by
        simpa [bag, new_bag T neighbors j] using hv
      rcases List.mem_cons.mp hv' with he | hm
      · exact Or.inr ⟨j,rfl,Or.inl he⟩
      · rcases List.mem_map.mp hm with ⟨a,ha,e⟩
        exact Or.inr ⟨j,rfl,Or.inr ⟨a,e.symm,ha⟩⟩
  refine ⟨⟨T.m+k,bag,par,top,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hp hi
    rcases splitBag hi with ho | ⟨j,e⟩
    · rw [atOld ho]; exact T.parent_lt hp ho
    · subst i
      rw [atNew j]
      have := anchorValid j.val j.isLt
      omega
  · intro v
    rcases split_vertex v with ⟨a,rfl⟩ | ⟨j,rfl⟩
    · change liftedTop T (Fin.castAdd k a) < T.m+k ∧
        Fin.castAdd k a ∈ liftedBag T neighbors (liftedTop T (Fin.castAdd k a))
      rw [old_top]
      rcases T.top_mem a with ⟨hm,hmem⟩
      exact ⟨by omega,old_mem T neighbors hm hmem⟩
    · change liftedTop T (Fin.natAdd n j) < T.m+k ∧
        Fin.natAdd n j ∈ liftedBag T neighbors (liftedTop T (Fin.natAdd n j))
      rw [new_top]
      exact ⟨by have := j.isLt; omega,new_mem T neighbors j⟩
  · intro i v hi hv
    rcases inv hi hv with ⟨a,rfl,ho,ha⟩ | ⟨j,rfl,hh⟩
    · change liftedTop T (Fin.castAdd k a) ≤ i
      rw [old_top]
      exact T.top_le ho ha
    · rcases hh with e | ⟨a,e,_⟩
      · subst v
        change liftedTop T (Fin.natAdd n j) ≤ T.m+j.val
        rw [new_top]
        exact Nat.le_refl _
      · subst v
        change liftedTop T (Fin.castAdd k a) ≤ T.m+j.val
        rw [old_top]
        have := (T.top_mem a).1
        omega
  · intro i v hi hv hne
    rcases inv hi hv with ⟨a,rfl,ho,ha⟩ | ⟨j,rfl,hh⟩
    · change i ≠ liftedTop T (Fin.castAdd k a) at hne
      rw [old_top] at hne
      change Fin.castAdd k a ∈ bag (par i)
      rw [atOld ho]
      have hpi : T.parent i < T.m := by
        have htop := T.top_le ho ha
        have hpos : 0<i := by omega
        exact Nat.lt_trans (T.parent_lt hpos ho) ho
      exact old_mem T neighbors hpi (T.up ho ha hne)
    · rcases hh with e | ⟨a,e,ha⟩
      · subst v
        change T.m + j.val ≠ liftedTop T (Fin.natAdd n j) at hne
        rw [new_top] at hne
        exact False.elim (hne rfl)
      · subst v
        change Fin.castAdd k a ∈ bag (par (T.m+j.val))
        rw [atNew j]
        exact old_mem T neighbors (anchorValid j.val j.isLt) (atAnchor j.val j.isLt a ha)
  · intro u v he
    rcases edgeAllowed u v he with ⟨a,b,rfl,rfl,hab⟩ | ⟨j,a,ha,hh⟩
    · rcases T.edge a b hab with ⟨i,hi,hma,hmb⟩
      exact ⟨i,by omega,old_mem T neighbors hi hma,old_mem T neighbors hi hmb⟩
    · have hj := j.isLt
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨T.m+j.val,by omega,attach_mem T neighbors j a ha,new_mem T neighbors j⟩
      · exact ⟨T.m+j.val,by omega,new_mem T neighbors j,attach_mem T neighbors j a ha⟩
  · intro i hi
    rcases splitBag hi with ho | ⟨j,e⟩
    · change (liftedBag (k:=k) T neighbors i).length ≤ w+1
      rw [old_bag T neighbors ho, List.length_map]
      exact baseWidth i ho
    · subst i
      change (liftedBag (k:=k) T neighbors (T.m+j.val)).length ≤ w+1
      rw [new_bag, List.length_cons, List.length_map]
      have := short j.val j.isLt
      omega

end PlanarV2

#print axioms PlanarV2.attach_width

