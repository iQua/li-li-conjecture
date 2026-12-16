import UnitDataData
import UnitXor
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem counts : data.sites = 374 ∧ data.links.length = 574 ∧ data.inputs = 60 := by decide +kernel
theorem code : CodeChecks data := by constructor <;> decide +kernel
theorem coding_rounds (b i : Nat) (hb : b < 2044) (hl : data.inputs ≤ i) (hh : i < data.outputs) :
    1 ≤ timeAt data b i ∧ timeAt data b i ≤ 2053 :=
  within_rounds data code 2044 b i hb hl hh
#print axioms counts
#print axioms code
#print axioms coding_rounds
end ThreeFansUnit.Bipartite374
