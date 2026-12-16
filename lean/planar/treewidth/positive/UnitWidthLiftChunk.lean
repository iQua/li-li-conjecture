
import UnitWidthLiftData

namespace ThreeFansUnit.Bipartite374

open PlanarV2

theorem attach_all_chunks {α : Type} (p : α → Bool) (l : List α) (n off : Nat)
    (hlen : l.length ≤ off + n * 16)
    (checks : ∀ i : Fin n, ((l.drop (off + i.val * 16)).take 16).all p = true) :
    (l.drop off).all p = true := by
  induction n generalizing off with
  | zero =>
    have hle : l.length ≤ off := by omega
    simp [List.drop_eq_nil_of_le hle]
  | succ n ih =>
    have hfirst : ((l.drop off).take 16).all p = true := by
      simpa using checks ⟨0, Nat.zero_lt_succ _⟩
    have hremain : (l.drop (off+16)).all p = true := by
      apply ih (off + 16) (by omega)
      intro i
      have h := checks i.succ
      change ((l.drop (off + (i.val+1)*16)).take 16).all p = true at h
      obtain eq : off + (i.val+1)*16 = off+16+i.val*16 := by omega
      simpa only [eq] using h
    have eq := List.take_append_drop 16 (l.drop off)
    rw [← eq, List.all_append, hfirst, List.drop_drop, hremain]
    rfl

end ThreeFansUnit.Bipartite374

