import Generalizations.BGS.Incidence
import Mathlib.Data.Fintype.Perm

/-!
# Finite permutation covers and color-preserving switches

This gives the concrete finite search space for an elementary quantitative
high-girth construction.  Each pair of colors is a perfect matching described
by a permutation of q sheets.  Switching two matching edges is an explicit
permutation transposition.

The shortest-cycle elimination and neighborhood counting arguments are NOT
proved by this module.  In particular no quantitative high-girth existence
theorem is asserted here.
-/

namespace LiLi.Generalizations.BGS

open LiLi.InputFamily

abbrev CoverPermutations (d k q : ℕ) := Fin k → Fin d → Equiv.Perm (Fin q)

def permutationIncidence {d k q : ℕ} (π : CoverPermutations d k q) :
    ((Fin k × Fin q) × Fin d) ≃ ((Fin d × Fin q) × Fin k) where
  toFun p := ((p.2,π p.1.1 p.2 p.1.2),p.1.1)
  invFun p := ((p.2,(π p.2 p.1.1).symm p.1.2),p.1.1)
  left_inv := by rintro ⟨⟨b,x⟩,a⟩; simp
  right_inv := by rintro ⟨⟨a,x⟩,b⟩; simp

def permutationCover (d k q : ℕ) (hd : 0 < d) (hk : 0 < k) (hq : 0 < q)
    (π : CoverPermutations d k q) : ColoredCover d k where
  nLeft := k*q
  nRight := d*q
  left_nonempty := Nat.mul_pos hk hq
  right_nonempty := Nat.mul_pos hd hq
  edgeEquiv :=
    ((finProdFinEquiv : (Fin k × Fin q) ≃ Fin (k*q)).symm.prodCongr (Equiv.refl (Fin d))).trans
      ((permutationIncidence π).trans
        ((finProdFinEquiv : (Fin d × Fin q) ≃ Fin (d*q)).prodCongr (Equiv.refl (Fin k))))
  leftType l := ((finProdFinEquiv : (Fin k × Fin q) ≃ Fin (k*q)).symm l).1
  rightType r := ((finProdFinEquiv : (Fin d × Fin q) ≃ Fin (d*q)).symm r).1
  first_color := by intro l a; simp [permutationIncidence]
  second_color := by intro l a; simp [permutationIncidence]

def permutationGraph {d k q : ℕ} (π : CoverPermutations d k q) :
    SimpleGraph ((Fin k × Fin q) ⊕ (Fin d × Fin q)) where
  Adj u v := match u,v with
    | Sum.inl (b,x), Sum.inr (a,y) => π b a x = y
    | Sum.inr (a,y), Sum.inl (b,x) => π b a x = y
    | _,_ => False
  symm := ⟨by rintro (u | u) (v | v) <;> simp_all⟩
  loopless := ⟨by rintro (u | u) <;> simp_all⟩

def switchMatching {d k q : ℕ} (π : CoverPermutations d k q)
    (b : Fin k) (a : Fin d) (x y : Fin q) : CoverPermutations d k q :=
  fun j c => if j = b ∧ c = a then π j c * Equiv.swap x y else π j c

theorem switchMatching_at {d k q : ℕ} (π : CoverPermutations d k q)
    (b : Fin k) (a : Fin d) (x y : Fin q) :
    switchMatching π b a x y b a = π b a * Equiv.swap x y := by
  simp [switchMatching]

theorem switchMatching_else {d k q : ℕ} (π : CoverPermutations d k q)
    (b j : Fin k) (a c : Fin d) (x y : Fin q) (h : ¬ (j = b ∧ c = a)) :
    switchMatching π b a x y j c = π j c := by
  simp [switchMatching,h]

theorem switchMatching_x {d k q : ℕ} (π : CoverPermutations d k q)
    (b : Fin k) (a : Fin d) (x y : Fin q) :
    switchMatching π b a x y b a x = π b a y := by
  simp [switchMatching,Equiv.Perm.mul_apply]

theorem switchMatching_y {d k q : ℕ} (π : CoverPermutations d k q)
    (b : Fin k) (a : Fin d) (x y : Fin q) :
    switchMatching π b a x y b a y = π b a x := by
  simp [switchMatching,Equiv.Perm.mul_apply]

theorem switchMatching_involutive {d k q : ℕ} (π : CoverPermutations d k q)
    (b : Fin k) (a : Fin d) (x y : Fin q) :
    switchMatching (switchMatching π b a x y) b a x y = π := by
  funext j c
  by_cases h : j = b ∧ c = a
  · simp [switchMatching,h,mul_assoc]
  · simp [switchMatching,h]

theorem permutationCover_sizes (d k q : ℕ) (hd : 0 < d) (hk : 0 < k) (hq : 0 < q)
    (π : CoverPermutations d k q) :
    (permutationCover d k q hd hk hq π).nLeft = k*q ∧
    (permutationCover d k q hd hk hq π).nRight = d*q := ⟨rfl,rfl⟩

#print axioms permutationCover
#print axioms switchMatching_involutive

end LiLi.Generalizations.BGS
