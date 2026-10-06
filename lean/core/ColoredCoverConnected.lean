import InputFamily

/-!
# Connected component restriction of an actual finite colored cover

Every incident edge of a component is retained. Its complementary color laws
and local degrees therefore survive, and cycles inject into the original
cover. This is a construction, not an assumed connected-cover theorem.
-/

namespace LiLi.ColoredCoverConnected

open LiLi.InputFamily

variable {d k : ℕ} (C : ColoredCover d k)

abbrev LeftPart (Q : C.graph.ConnectedComponent) :=
  {l : Fin C.nLeft // Sum.inl l ∈ Q.supp}

abbrev RightPart (Q : C.graph.ConnectedComponent) :=
  {r : Fin C.nRight // Sum.inr r ∈ Q.supp}

noncomputable def componentEdges (Q : C.graph.ConnectedComponent) :
    (LeftPart C Q × Fin d) ≃ (RightPart C Q × Fin k) where
  toFun lc :=
    (⟨(C.edgeEquiv (lc.1.val,lc.2)).1,
      Q.mem_supp_of_adj_mem_supp lc.1.property (show C.graph.Adj
        (Sum.inl lc.1.val) (Sum.inr (C.edgeEquiv (lc.1.val,lc.2)).1) from ⟨lc.2,rfl⟩)⟩,
      (C.edgeEquiv (lc.1.val,lc.2)).2)
  invFun rj :=
    (⟨(C.edgeEquiv.symm (rj.1.val,rj.2)).1,
      Q.mem_supp_of_adj_mem_supp rj.1.property (show C.graph.Adj
        (Sum.inr rj.1.val) (Sum.inl (C.edgeEquiv.symm (rj.1.val,rj.2)).1) from
        ⟨(C.edgeEquiv.symm (rj.1.val,rj.2)).2,
          by simpa using congrArg Prod.fst (C.edgeEquiv.apply_symm_apply (rj.1.val,rj.2))⟩)⟩,
      (C.edgeEquiv.symm (rj.1.val,rj.2)).2)
  left_inv := by
    rintro ⟨l,c⟩
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  right_inv := by
    rintro ⟨r,j⟩
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp

noncomputable def componentVertexEquiv (Q : C.graph.ConnectedComponent) :
    (LeftPart C Q ⊕ RightPart C Q) ≃ Q where
  toFun := fun v => match v with
    | Sum.inl l => ⟨Sum.inl l.val,l.property⟩
    | Sum.inr r => ⟨Sum.inr r.val,r.property⟩
  invFun v := match v with
    | ⟨Sum.inl l,hl⟩ => Sum.inl ⟨l,hl⟩
    | ⟨Sum.inr r,hr⟩ => Sum.inr ⟨r,hr⟩
  left_inv := by rintro (l | r) <;> rfl
  right_inv := by rintro ⟨l | r,h⟩ <;> rfl

/-- Select the component of one left vertex, retain all local interfaces,
and reindex both finite sides. No regularity/color hypothesis is lost. -/
theorem connected_cover_of_cover (hd : 0 < d) (_hk : 0 < k) {g : ℕ}
    (hg : C.GirthAtLeast g) :
    ∃ D : ColoredCover d k, D.graph.Connected ∧ D.GirthAtLeast g := by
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
  refine ⟨D, iso.connected_iff.mpr Q.connected_toSimpleGraph, ?_⟩
  let inc : D.graph →g C.graph := Q.toSimpleGraph_hom.comp iso.toHom
  have hinc : Function.Injective inc := Subtype.val_injective.comp iso.injective
  intro v p hp
  have hh := hg (inc v) (p.map inc) (hp.map hinc)
  simpa using hh

#print axioms connected_cover_of_cover

end LiLi.ColoredCoverConnected
