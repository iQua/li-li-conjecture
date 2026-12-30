import Std

/-!
A list of block sizes packs into consecutive positions. Zero-length
blocks cost no positions. The same packing indexes source coordinates
and reserves physical slots on undirected edges.
-/

namespace ThreeFans.Blocks

def pos (ws : List Nat) (i a : Nat) := (ws.take i).sum + a

theorem bound {ws : List Nat} {i a : Nat} (h : a < ws.getD i 0) :
    pos ws i a < ws.sum := by
  induction ws generalizing i with
  | nil => simp at h
  | cons w ws ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero] at h; simp [pos]; omega
    | succ i =>
      rw [List.getD_cons_succ] at h
      have t := ih h
      simp only [pos, List.take_succ_cons, List.sum_cons] at t ⊢
      omega

theorem unique {ws : List Nat} {i j a b : Nat}
    (ha : a < ws.getD i 0) (hb : b < ws.getD j 0)
    (h : pos ws i a = pos ws j b) : i = j ∧ a = b := by
  induction ws generalizing i j with
  | nil => simp at ha
  | cons w ws ih =>
    cases i <;> cases j <;>
      simp only [pos, List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons,
        List.getD_cons_zero, List.getD_cons_succ] at ha hb h
    · omega
    · omega
    · omega
    · have e := ih ha hb (by unfold pos; omega)
      omega

theorem cover (ws : List Nat) (k : Nat) (hk : k < ws.sum) :
    ∃ i a, i < ws.length ∧ a < ws.getD i 0 ∧ pos ws i a = k := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    rw [List.sum_cons] at hk
    by_cases h : k < w
    · exact ⟨0, k, by simp, by simpa, by simp [pos]⟩
    obtain ⟨i, a, hi, ha, eq⟩ := ih (k-w) (by omega)
    refine ⟨i+1, a, by simpa, by simpa, ?_⟩
    simp only [pos, List.take_succ_cons, List.sum_cons] at eq ⊢
    omega

theorem member {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem width {α : Type} (xs : List α) (f : α → Nat) {i : Nat}
    (hi : i < xs.length) (d : α) :
    (xs.map f).getD i 0 = f (xs.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

theorem map_cover {α : Type} (xs : List α) (f : α → Nat) (d : α)
    {k : Nat} (hk : k < (xs.map f).sum) :
    ∃ i a, i < xs.length ∧ a < f (xs.getD i d) ∧ pos (xs.map f) i a = k := by
  obtain ⟨i, a, hi, ha, he⟩ := cover _ k hk
  rw [List.length_map] at hi
  rw [width xs f hi d] at ha
  exact ⟨i, a, hi, ha, he⟩

theorem count_width {α : Type} [DecidableEq α] (xs : List α) (k : α) (n : Nat) :
    (xs.map fun x => if x = k then n else 0).sum = xs.count k * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : x = k
    · simp [h, Nat.add_mul, Nat.add_comm]
    · simp [h]

theorem earlier {a b r s f : Nat} (hab : a < b) (hr : r < f) :
    a * f + r < b * f + s := by
  have h := Nat.mul_le_mul_right f hab
  rw [Nat.succ_mul] at h
  omega

theorem split {x y c : Nat} (hq : x / c = y / c) (hr : x % c = y % c) : x = y := by
  have h := Nat.div_add_mod x c
  rw [hq, hr, Nat.div_add_mod] at h
  exact h.symm

end ThreeFans.Blocks
