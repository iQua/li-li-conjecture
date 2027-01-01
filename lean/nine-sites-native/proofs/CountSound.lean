import CountCPU
import CountFromCover

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace NineSites.Replay.Count
open Topo

theorem parallel_eq (d : Data) (l : List Nat) :
    parallel d l = l.map (interval d) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [parallel, List.map_cons] at ih ⊢
    rw [ih]
    rfl

theorem subtotals {d : Data} (k : Nat) {u v : Nat}
    (h : ((List.range k).map (interval d)).foldl plus (some (0,0)) = some (u,v)) :
    part d 0 (min d.size (1000*k)) = some (u,v) := by
  induction k generalizing u v with
  | zero => simpa [part] using h
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append] at h
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at h
    cases hx : ((List.range k).map (interval d)).foldl plus (some (0,0)) with
    | none => rw [hx] at h; contradiction
    | some p =>
      obtain ⟨u₁,v₁⟩ := p
      cases hy : interval d k with
      | none => rw [hx, hy] at h; contradiction
      | some q =>
        obtain ⟨u₂,v₂⟩ := q
        rw [hx, hy] at h
        cases h
        have prev := ih hx
        unfold interval at hy
        let b := d.extract (1000*k) (1000*k+1000)
        have bs : b.size = min (1000*k+1000) d.size - 1000*k := by simp [b]
        change part b 0 b.size = some (u₂,v₂) at hy
        by_cases hlt : 1000*k < d.size
        · rw [min_eq_right hlt.le] at prev
          rw [part_shift (data := d) (a := 1000*k) _ fun i hi => ?_] at hy
          · have ht := part_add prev (by rw [zero_add]; exact hy)
            rw [bs] at ht
            rwa [show min d.size (1000 * (k+1)) = 1000*k +
              (min (1000*k+1000) d.size - 1000*k) by omega]
          · rw [bs] at hi
            rw [getD_lt _ _ (by rw [bs]; omega), getD_lt _ _ (by omega)]
            simp [b]
        · have hb : b.size = 0 := by omega
          rw [hb] at hy
          obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp (Option.some.inj hy)
          simp only at h₁ h₂
          rw [← h₁, ← h₂, Nat.add_zero, Nat.add_zero,
            show min d.size (1000 * (k+1)) = min d.size (1000*k) by omega]
          exact prev

theorem sound {d : Data} (h : check d = true) : Census d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, parallel_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have he := subtotals 1057 h.2
  rw [min_eq_left (by rw [h.1.1]; decide)] at he
  exact he

#print axioms sound
end NineSites.Replay.Count
