import FixedCut
import SixModel

namespace SixFans
open ThreeFans

private theorem contribution (s d : Bool) (w n : Nat) :
    (if s = d then 0 else w*n) =
    ((if s && !d then w else 0) + (if !s && !!d then w else 0))*n := by
  cases s <;> cases d <;> simp

theorem cut_volume (inside : Nat → Bool) (a b n : Nat) :
    (FixedCode.cutVolumes supply inside (fun i => wt a b i * n)).sum =
      crossing inside a b * n := by
  simp only [FixedCode.cutVolumes, crossing, incoming, outgoing]
  induction supply.ids with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [contribution, Nat.add_mul]
    omega

/-- Both directions contribute to the demand across the cut. The 83-fold
link capacities already count every slot available in one round. -/
theorem fixed_cut_bound (inside : Nat → Bool) (a b n t : Nat) {A : Type} {q : Nat}
    (alphabet : Alphabet A q) (c : FixedCode A supply (fun i => wt a b i * n) t) :
    crossing inside a b * n ≤ cutCost inside * t := by
  have bound := c.cut_bound alphabet inside
  rw [cut_volume] at bound
  exact bound

theorem fixed_cut_A (n t : Nat) (A : Type) (q : Nat)
    (alphabet : Alphabet A q) (c : FixedCode A supply (fun i => wt 1 13 i * n) t) :
    13*n ≤ 83*t := by
  have k := fixed_cut_bound single 1 13 n t alphabet c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cost, crossed, _⟩ := budgets
  rw [crossed, cost] at k
  omega

theorem fixed_cut_B (n t : Nat) (A : Type) (q : Nat)
    (alphabet : Alphabet A q) (c : FixedCode A supply (fun i => wt 12 13 i * n) t) :
    664*(13*n) ≤ 663*(83*t) := by
  have k := fixed_cut_bound chosen 12 13 n t alphabet c
  obtain ⟨_, _, _, _, cost, _, _, _, crossed, _⟩ := budgets
  rw [crossed, cost] at k
  omega

theorem fixed_cut_bounds :
    (∀ (n t : Nat) (A : Type) (q : Nat), Alphabet A q →
      FixedCode A supply (fun i => wt 1 13 i * n) t → 13*n ≤ 83*t) ∧
    (∀ (n t : Nat) (A : Type) (q : Nat), Alphabet A q →
      FixedCode A supply (fun i => wt 12 13 i * n) t → 664*(13*n) ≤ 663*(83*t)) :=
  ⟨fixed_cut_A, fixed_cut_B⟩

end SixFans

#print axioms SixFans.fixed_cut_bounds
