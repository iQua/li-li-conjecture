import Joined
import UnitBase
import UnitWidthLiftData

namespace ThreeFansUnit.Bipartite374

def metric (a b : Nat) : Nat := ThreeFans.Joined.data.level a b

def rootOwner (s : Nat) : Fin 27 := (liftedneighbors (s-27)).headD 0

def potentials (s v : Nat) : Nat :=
  if 254 ≤ s ∧ s < 314 then
    let r := (rootOwner s).val
    if v < 27 then 2 * metric r v
    else
      match liftedneighbors (v-27) with
      | [a,b] => 2 * min (metric r a.val) (metric r b.val) + 1
      | [a] => 2 * metric r a.val
      | _ => 0
  else 0

end ThreeFansUnit.Bipartite374
