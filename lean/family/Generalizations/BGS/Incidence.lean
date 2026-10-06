import InputFamily

/-!
# Color multiplicities in the concrete BGS incidence cover

This module uses the existing, constructive `ColoredCover` interface.  It
proves the common multiplicity of every left and right color class directly
from the incidence equivalence.  Connectedness is not needed for these
identities, so they remain true after the already-proved connected-component
restriction.

No quantitative high-girth existence assertion is made here.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

variable {d k : ℕ} (C : ColoredCover d k)

abbrev LeftFiber (b : Fin k) := {l : Fin C.nLeft // C.leftType l = b}
abbrev RightFiber (a : Fin d) := {r : Fin C.nRight // C.rightType r = a}

theorem inverse_first_color (r : Fin C.nRight) (b : Fin k) :
    (C.edgeEquiv.symm (r,b)).2 = C.rightType r := by
  have h := C.first_color (C.edgeEquiv.symm (r,b)).1
    (C.edgeEquiv.symm (r,b)).2
  simpa using h.symm

theorem inverse_second_color (r : Fin C.nRight) (b : Fin k) :
    C.leftType (C.edgeEquiv.symm (r,b)).1 = b := by
  have h := C.second_color (C.edgeEquiv.symm (r,b)).1
    (C.edgeEquiv.symm (r,b)).2
  simpa using h.symm

/-- Each pair of color classes is joined by an actual perfect matching. -/
def colorFiberEquiv (b : Fin k) (a : Fin d) : LeftFiber C b ≃ RightFiber C a where
  toFun l := ⟨(C.edgeEquiv (l.val,a)).1, C.first_color l.val a⟩
  invFun r := ⟨(C.edgeEquiv.symm (r.val,b)).1, inverse_second_color C r.val b⟩
  left_inv l := by
    apply Subtype.ext
    change (C.edgeEquiv.symm ((C.edgeEquiv (l.val,a)).1,b)).1 = l.val
    have he : C.edgeEquiv (l.val,a) = ((C.edgeEquiv (l.val,a)).1,b) := by
      apply Prod.ext
      · rfl
      · exact (C.second_color l.val a).trans l.property
    rw [← he]
    simp
  right_inv r := by
    apply Subtype.ext
    change (C.edgeEquiv ((C.edgeEquiv.symm (r.val,b)).1,a)).1 = r.val
    have he : C.edgeEquiv.symm (r.val,b) = ((C.edgeEquiv.symm (r.val,b)).1,a) := by
      apply Prod.ext
      · rfl
      · exact (inverse_first_color C r.val b).trans r.property
    rw [← he]
    simp

theorem color_fiber_card_eq (b : Fin k) (a : Fin d) :
    Fintype.card (LeftFiber C b) = Fintype.card (RightFiber C a) :=
  Fintype.card_congr (colorFiberEquiv C b a)

/-- Fixing a right color identifies all left vertices with a product. -/
def leftProductEquiv (a : Fin d) : Fin C.nLeft ≃ (Fin k × RightFiber C a) where
  toFun l := (C.leftType l, ⟨(C.edgeEquiv (l,a)).1,C.first_color l a⟩)
  invFun p := (C.edgeEquiv.symm (p.2.val,p.1)).1
  left_inv l := by
    have he : C.edgeEquiv (l,a) = ((C.edgeEquiv (l,a)).1,C.leftType l) := by
      apply Prod.ext
      · rfl
      · exact C.second_color l a
    change (C.edgeEquiv.symm ((C.edgeEquiv (l,a)).1,C.leftType l)).1 = l
    rw [← he]
    simp
  right_inv p := by
    apply Prod.ext
    · exact inverse_second_color C p.2.val p.1
    · apply Subtype.ext
      change (C.edgeEquiv ((C.edgeEquiv.symm (p.2.val,p.1)).1,a)).1 = p.2.val
      have he : C.edgeEquiv.symm (p.2.val,p.1) =
          ((C.edgeEquiv.symm (p.2.val,p.1)).1,a) := by
        apply Prod.ext
        · rfl
        · exact (inverse_first_color C p.2.val p.1).trans p.2.property
      rw [← he]
      simp

/-- The corresponding product presentation on the right side. -/
def rightProductEquiv (b : Fin k) : Fin C.nRight ≃ (Fin d × LeftFiber C b) where
  toFun r := (C.rightType r,
    ⟨(C.edgeEquiv.symm (r,b)).1,inverse_second_color C r b⟩)
  invFun p := (C.edgeEquiv (p.2.val,p.1)).1
  left_inv r := by
    have he : C.edgeEquiv.symm (r,b) =
        ((C.edgeEquiv.symm (r,b)).1,C.rightType r) := by
      apply Prod.ext
      · rfl
      · exact inverse_first_color C r b
    change (C.edgeEquiv ((C.edgeEquiv.symm (r,b)).1,C.rightType r)).1 = r
    rw [← he]
    simp
  right_inv p := by
    apply Prod.ext
    · exact C.first_color p.2.val p.1
    · apply Subtype.ext
      change (C.edgeEquiv.symm ((C.edgeEquiv (p.2.val,p.1)).1,b)).1 = p.2.val
      have he : C.edgeEquiv (p.2.val,p.1) =
          ((C.edgeEquiv (p.2.val,p.1)).1,b) := by
        apply Prod.ext
        · rfl
        · exact (C.second_color p.2.val p.1).trans p.2.property
      rw [← he]
      simp

theorem left_card_eq (a : Fin d) :
    C.nLeft = k * Fintype.card (RightFiber C a) := by
  simpa using Fintype.card_congr (leftProductEquiv C a)

theorem right_card_eq (b : Fin k) :
    C.nRight = d * Fintype.card (LeftFiber C b) := by
  simpa using Fintype.card_congr (rightProductEquiv C b)

/-- A single positive integer is the multiplicity of every color class. -/
theorem exists_color_multiplicity (hd : 0 < d) (hk : 0 < k) :
    ∃ q : ℕ, 0 < q ∧ C.nLeft = k*q ∧ C.nRight = d*q ∧
      (∀ b, Fintype.card (LeftFiber C b) = q) ∧
      (∀ a, Fintype.card (RightFiber C a) = q) := by
  classical
  let a₀ : Fin d := ⟨0,hd⟩
  let b₀ : Fin k := ⟨0,hk⟩
  let q := Fintype.card (RightFiber C a₀)
  have hL : C.nLeft = k*q := left_card_eq C a₀
  have hq : 0 < q := by
    have hp : 0 < k*q := by rw [← hL]; exact C.left_nonempty
    by_contra hn
    have hz : q = 0 := by omega
    simp [hz] at hp
  have hleft (b : Fin k) : Fintype.card (LeftFiber C b) = q :=
    color_fiber_card_eq C b a₀
  refine ⟨q,hq,hL,?_,hleft,?_⟩
  · rw [right_card_eq C b₀, hleft b₀]
  · intro a
    exact (color_fiber_card_eq C b₀ a).symm.trans (hleft b₀)

#print axioms colorFiberEquiv
#print axioms exists_color_multiplicity

end LiLi.Generalizations.BGS
