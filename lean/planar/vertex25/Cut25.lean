import Witness25
import Cut

/-!
The cut at F7, which is vertex 16 in sites25.txt. Its two links have
capacities 5 and 1. Two messages leave F7 and four arrive there.
-/

namespace ThreeFans.Witness25
set_option maxRecDepth 16384

theorem cut_counts :
    data.fromSite 16 = 2 ∧ data.toSite 16 = 4 ∧ data.incident 16 = 6 := by
  decide +kernel

theorem coding_upper (n t : Nat)
    (p : Dialog (Fin (2^(data.fromSite 16 * n))) (Fin (2^(data.toSite 16 * n))))
    (h : ∀ x y, p.ok x y) (budget : p.depth ≤ data.incident 16 * t) : n ≤ t :=
  data.tight_cut 16 (by unfold Network.Tight; decide +kernel) n t p h budget

#print axioms coding_upper

end ThreeFans.Witness25
