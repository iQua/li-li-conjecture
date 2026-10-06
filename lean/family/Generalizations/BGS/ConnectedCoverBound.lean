import ColoredCoverConnected

/-! Connected restriction with both finite side bounds retained. -/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily LiLi.ColoredCoverConnected

variable {d k : ℕ} (C : ColoredCover d k)

/-- Select the component of one left vertex, retain all local interfaces,
and reindex both finite sides. No regularity/color hypothesis is lost. -/
theorem connected_cover_of_cover_bounded (hd : 0 < d) (_hk : 0 < k) {g : ℕ}
    (hg : C.GirthAtLeast g) :
    ∃ D : ColoredCover d k, D.graph.Connected ∧ D.GirthAtLeast g ∧
      D.nLeft ≤ C.nLeft ∧ D.nRight ≤ C.nRight := by
  classical
  let l₀ : Fin C.nLeft := ⟨0,C.left_nonempty⟩
  let c₀ : Fin d := ⟨0,hd⟩
  let Q := C.graph.connectedComponentMk (Sum.inl l₀)
  have hl₀ : Sum.inl l₀ ∈ Q.supp := rfl
  have hr₀ : Sum.inr (C.edgeEquiv (l₀,c₀)).1 ∈ Q.supp :=
    Q.mem_supp_of_adj_mem_supp hl₀ ⟨c₀,rfl⟩
  let L := LeftPart C Q
  let R := RightPart C Q
  let LF : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let RF : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let ed : (Fin (Fintype.card L) × Fin d) ≃ (Fin (Fintype.card R) × Fin k) :=
    (Equiv.prodCongr LF (Equiv.refl _)).trans
      ((componentEdges C Q).trans (Equiv.prodCongr RF.symm (Equiv.refl _)))
  let D : ColoredCover d k := {
    nLeft := Fintype.card L
    nRight := Fintype.card R
    left_nonempty := Fintype.card_pos_iff.mpr ⟨⟨l₀,hl₀⟩⟩
    right_nonempty := Fintype.card_pos_iff.mpr ⟨⟨(C.edgeEquiv (l₀,c₀)).1,hr₀⟩⟩
    edgeEquiv := ed
    leftType := fun l => C.leftType (LF l).val
    rightType := fun r => C.rightType (RF r).val
    first_color := by
      intro l c
      simpa [ed,componentEdges] using C.first_color (LF l).val c
    second_color := by
      intro l c
      simpa [ed,componentEdges] using C.second_color (LF l).val c }
  let ve : (Fin D.nLeft ⊕ Fin D.nRight) ≃ Q :=
    (Equiv.sumCongr LF RF).trans (componentVertexEquiv C Q)
  have right_eq (s : R) (r : Fin (Fintype.card R)) : RF.symm s = r ↔ s.val = (RF r).val := by
    constructor
    · intro h
      have hh := congrArg RF h
      simp only [RF.apply_symm_apply] at hh
      exact congrArg Subtype.val hh
    · intro h
      apply RF.injective
      simpa only [RF.apply_symm_apply] using (Subtype.ext h : s = RF r)
  have iso : D.graph ≃g Q.toSimpleGraph := {
    toEquiv := ve
    map_rel_iff' := by
      rintro (l | r) (l' | r')
      · change False ↔ False
        rfl
      · change (∃ c, (C.edgeEquiv ((LF l).val,c)).1 = (RF r').val) ↔
          (∃ c, (ed (l,c)).1 = r')
        simp [ed,componentEdges,right_eq]
      · change (∃ c, (C.edgeEquiv ((LF l').val,c)).1 = (RF r).val) ↔
          (∃ c, (ed (l',c)).1 = r)
        simp [ed,componentEdges,right_eq]
      · change False ↔ False
        rfl }
  refine ⟨D, iso.connected_iff.mpr Q.connected_toSimpleGraph, ?_, ?_, ?_⟩
  · let inc : D.graph →g C.graph := Q.toSimpleGraph_hom.comp iso.toHom
    have hinc : Function.Injective inc := Subtype.val_injective.comp iso.injective
    intro v p hp
    have hh := hg (inc v) (p.map inc) (hp.map hinc)
    simpa using hh

  · change Fintype.card {l : Fin C.nLeft // Sum.inl l ∈ Q.supp} ≤ C.nLeft
    exact (Fintype.card_subtype_le (fun l : Fin C.nLeft => Sum.inl l ∈ Q.supp)).trans_eq (Fintype.card_fin _)
  · change Fintype.card {r : Fin C.nRight // Sum.inr r ∈ Q.supp} ≤ C.nRight
    exact (Fintype.card_subtype_le (fun r : Fin C.nRight => Sum.inr r ∈ Q.supp)).trans_eq (Fintype.card_fin _)

#print axioms connected_cover_of_cover_bounded

end LiLi.Generalizations.BGS
