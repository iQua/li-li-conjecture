import LiteralGluing
import ZipBag

namespace WidthTwoV2.BinaryBanks

open WidthTwoV2.Glue WidthTwoV2.BagRoot WidthTwoV2.CoordinateGlue
open WidthTwoV2.EmbeddingCompletion
open Module

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]
variable {n : Nat}

abbrev Axis (n : Nat) := Fin n × Bool

def selected (r : Fin n → Bool) (i : Fin n) : Axis n := (i,r i)

theorem selected_injective (r : Fin n→Bool) : Function.Injective (selected r) :=
  fun _ _ h => congrArg Prod.fst h

theorem selected_mask (r : Fin n→Bool) (i : Fin n) (b : Bool) :
    maskFrom (selected r) (i,b)=true ↔ b = r i := by
  rw [maskFrom_eq_true]
  constructor
  · rintro ⟨j,h⟩
    have hj := congrArg Prod.fst h
    change j=i at hj
    subst j
    exact (congrArg Prod.snd h).symm
  · intro h
    exact ⟨i,Prod.ext rfl h.symm⟩

theorem coords_inf (m₁ m₂ : Axis n→Bool) :
    (coordSpace (F:=F) m₁ ⊓ coordSpace m₂) =
      coordSpace (fun a => m₁ a && m₂ a) := by
  ext x
  constructor
  · rintro ⟨h₁,h₂⟩ a ha
    cases h : m₁ a
    · exact h₁ a h
    · have h' : m₂ a=false := by simpa [h] using ha
      exact h₂ a h'
  · intro hx
    constructor
    · intro a ha
      apply hx a
      simp [ha]
    · intro a ha
      apply hx a
      simp [ha]

noncomputable def intersection_equiv (u v : Fin n→Bool) :
    {a : Axis n // (maskFrom (selected u) a && maskFrom (selected v) a)=true} ≃
      {i : Fin n // u i=v i} := by
  classical
  refine
    { toFun := fun a => ⟨a.val.1,?_⟩
      invFun := fun i => ⟨selected u i.val,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := Bool.and_eq_true_iff.mp a.property
    exact ((selected_mask u _ _).mp h.1).symm.trans ((selected_mask v _ _).mp h.2)
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨(selected_mask u _ _).mpr rfl,(selected_mask v _ _).mpr i.property⟩
  · intro a
    apply Subtype.ext
    exact Prod.ext rfl ((selected_mask u _ _).mp (Bool.and_eq_true_iff.mp a.property).1).symm
  · intro i
    rfl

def binaryDistance (u v : Fin n→Bool) : Nat := Fintype.card {i : Fin n // u i≠v i}

theorem coordinate_distance (u v : Fin n→Bool) :
    Subspaces.distance n (coordSpace (F:=F) (maskFrom (selected u)))
        (coordSpace (maskFrom (selected v))) = binaryDistance u v := by
  classical
  rw [Subspaces.distance,coords_inf, ← (coordEquiv (F:=F) _).finrank_eq, Module.finrank_pi]
  rw [Fintype.card_congr (intersection_equiv u v)]
  simp [binaryDistance,Fintype.card_subtype_compl]

/-- Isomorphism on the selected axes. An inverse image under Q of a selected
    axis in the new bank is one of the old selected axes, not an arbitrary
    axis bearing the same coordinate. -/
theorem pullback_selected (base witness : Fin n→Bool) (Q : Reindex (Axis n))
    (h : ∀ a, maskFrom (selected witness) (Q.fwd a)=maskFrom (selected base) a)
    (i : Fin n) :
    Q.fwd (selected base (Q.rev (selected witness i)).1) = selected witness i := by
  let a := Q.rev (selected witness i)
  have hm : maskFrom (selected base) a=true := by
    rw [← h,show Q.fwd a = selected witness i from Q.rightInv _]
    exact (selected_mask _ _ _).mpr rfl
  have hcoord : selected base a.1 = a := by
    apply Prod.ext
    · rfl
    · exact ((selected_mask base _ _).mp hm).symm
  rw [hcoord,(Q.rightInv (selected witness i))]

/-- Construct all columns for u and exactly the differing coordinate columns
    for v. In a common reindexing their images are pairwise different. -/
noncomputable def selectColumns (u v : Fin n→Bool) (pu pv : Fin n→Fin n) :
    Fin (n+binaryDistance u v) → Fin n ⊕ Fin n := by
  classical
  let e : (Fin n ⊕ {i : Fin n // u i≠v i}) ≃ Fin (n+binaryDistance u v) :=
    Fintype.equivFinOfCardEq (by simp [binaryDistance])
  exact fun i => Sum.elim (fun j => Sum.inl (pu j)) (fun j => Sum.inr (pv j.val)) (e.symm i)

theorem selectColumns_inj (u v : Fin n→Bool) (pu pv : Fin n→Fin n)
    (left right : Fin n→Axis n) (hl : ∀ i, left (pu i) = selected u i)
    (hr : ∀ i, right (pv i) = selected v i) :
    Function.Injective (fun i => Sum.elim left right (selectColumns u v pu pv i)) := by
  classical
  have haux : Function.Injective (fun i : Fin n ⊕ {j : Fin n // u j≠v j} =>
      Sum.elim left right (Sum.elim (fun j => Sum.inl (pu j)) (fun j => Sum.inr (pv j.val)) i)) := by
    intro a b hab
    cases a with
    | inl x =>
        cases b with
        | inl y =>
            change left (pu x)=left (pu y) at hab
            rw [hl,hl] at hab
            exact congrArg Sum.inl (selected_injective u hab)
        | inr y =>
            change left (pu x)=right (pv y.val) at hab
            rw [hl,hr] at hab
            have hxy := congrArg Prod.fst hab
            change x=y.val at hxy
            subst x
            exact (y.property (congrArg Prod.snd hab)).elim
    | inr x =>
        cases b with
        | inl y =>
            change right (pv x.val)=left (pu y) at hab
            rw [hl,hr] at hab
            have hxy := congrArg Prod.fst hab
            change x.val=y at hxy
            subst y
            exact (x.property (congrArg Prod.snd hab).symm).elim
        | inr y =>
            change right (pv x.val)=right (pv y.val) at hab
            rw [hr,hr] at hab
            exact congrArg Sum.inr (Subtype.ext (selected_injective v hab))
  intro x y hxy
  unfold selectColumns at hxy
  exact (Equiv.injective _) (haux hxy)

#print axioms coordinate_distance
#print axioms pullback_selected
#print axioms selectColumns_inj
end WidthTwoV2.BinaryBanks

