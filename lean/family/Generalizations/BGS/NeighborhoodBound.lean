import Generalizations.BGS.PermutationCover
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Finite graph-radius bounds used in the quantitative matching-switch construction. -/

namespace LiLi.Generalizations.BGS

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def neighbors (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj u)

@[simp] theorem mem_neighbors (G : SimpleGraph V) (u v : V) :
    v ∈ neighbors G u ↔ G.Adj u v := by
  classical
  simp [neighbors]

noncomputable def radiusBall (G : SimpleGraph V) : ℕ → V → Finset V
  | 0, u => {u}
  | n+1, u => insert u ((neighbors G u).biUnion (radiusBall G n))

@[simp] theorem center_mem_radiusBall (G : SimpleGraph V) (n : ℕ) (u : V) :
    u ∈ radiusBall G n u := by
  cases n <;> simp [radiusBall]

theorem walk_end_mem_radiusBall (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) {n : ℕ} (h : p.length ≤ n) : v ∈ radiusBall G n u := by
  classical
  induction p generalizing n with
  | nil => exact center_mem_radiusBall G n _
  | @cons u w v huw p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨w,(mem_neighbors G u w).mpr huw,ih (by simpa using h)⟩

theorem walk_length_gt_of_not_mem_radiusBall (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) {n : ℕ} (h : v ∉ radiusBall G n u) : n < p.length := by
  by_contra hn
  exact h (walk_end_mem_radiusBall G p (by omega))

theorem radiusBall_card_le (G : SimpleGraph V) (Δ : ℕ)
    (degree_bound : ∀ u, (neighbors G u).card ≤ Δ) (n : ℕ) (u : V) :
    (radiusBall G n u).card ≤ (Δ+1)^n := by
  classical
  induction n generalizing u with
  | zero => simp [radiusBall]
  | succ n ih =>
    calc
      (radiusBall G (n+1) u).card ≤
          ((neighbors G u).biUnion (radiusBall G n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ v ∈ neighbors G u, (radiusBall G n v).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _v ∈ neighbors G u, (Δ+1)^n) + 1 := by
        exact Nat.add_le_add_right (Finset.sum_le_sum (fun v _ => ih v)) 1
      _ = (neighbors G u).card * (Δ+1)^n + 1 := by simp
      _ ≤ Δ * (Δ+1)^n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (degree_bound u)) 1
      _ ≤ (Δ+1)^(n+1) := by
        have hp : 1 ≤ (Δ+1)^n := Nat.one_le_pow n _ (by omega)
        rw [pow_succ]
        nlinarith

theorem two_radiusBalls_card_le (G : SimpleGraph V) (Δ : ℕ)
    (degree_bound : ∀ u, (neighbors G u).card ≤ Δ) (n : ℕ) (u v : V) :
    (radiusBall G n u ∪ radiusBall G n v).card ≤ 2*(Δ+1)^n := by
  calc
    _ ≤ (radiusBall G n u).card + (radiusBall G n v).card := Finset.card_union_le _ _
    _ ≤ (Δ+1)^n + (Δ+1)^n := Nat.add_le_add
      (radiusBall_card_le G Δ degree_bound n u) (radiusBall_card_le G Δ degree_bound n v)
    _ = _ := by omega

#print axioms walk_end_mem_radiusBall
#print axioms radiusBall_card_le

end LiLi.Generalizations.BGS
